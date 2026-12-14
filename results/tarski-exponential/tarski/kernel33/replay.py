"""Offline Lean 4.33.1 replay of the exact Tarski proof archive.

Requires Python with standard compression.zstd and a native Lean 4.33.1
installation. Neither Mathlib nor an imported theorem object is used.
"""
from argparse import ArgumentParser
from datetime import datetime,timezone
from pathlib import Path
import hashlib,json,os,resource,shutil,subprocess,sys,uuid

HERE=Path(__file__).resolve().parent
ARCHIVE='18f4edc597bf49505bcf8c6159c9947e313f49b5a907cb3ffb4a4dde0469b307'
PROOF='88cec761e1e4c96f4685390318a261a48131ff28ced4ed1667fbb87e351181dc'
PACK='981afda15d8647fa41a9eec90536bbc88cec0fc91c064c8b81fca4fe023e9555'
LEAN='819816b2e0a3bf405af45ae5c7af2491d8f5bee6'
TARGET='2210d466bfaa3b25ea8e8c5b7b1f3255803cd9067de988bd0550b353a16399bb'
APPS='0851d7d8c087ef3b17f539c9246123f7fcd4245756f0b2f0dac7fbfd92d72c63'
LINK='d01ff2904e97b174ba17b64e18382b4ae219b378abdfd5ecbdde4b0993dded25'
def sha(f):
    with f.open('rb') as src:return hashlib.file_digest(src,'sha256').hexdigest()
def require(test,err):
    if not test:raise RuntimeError(err)
def stamp():return datetime.now(timezone.utc).isoformat()

def main():
    p=ArgumentParser(description=__doc__)
    p.add_argument('lean',type=Path,help='Lean 4.33.1 installation directory or path to its bin/lean')
    p.add_argument('archive',type=Path,help='native single-root NDJSON proof compressed with zstd')
    p.add_argument('out',type=Path,help='fresh output directory')
    p.add_argument('--tarski',type=Path,default=HERE.parent,help='directory containing verified target and linker inputs')
    p.add_argument('--prepare-only',action='store_true')
    args=p.parse_args()
    try:
        from compression import zstd
    except ImportError:
        p.error('Use Python 3.14 or later with compression.zstd enabled')
    tool,archive,out,base=map(Path.resolve,[args.lean,args.archive,args.out,args.tarski])
    if tool.is_file():
        require(tool.name=='lean','expected Lean installation or bin/lean')
        tool=tool.parent.parent
    compiler=tool/'bin/lean'
    frozen=base/'root/evidence/target.txt'
    checkapps=base/'native/evidence/target-check.txt'
    linker=base/'kernel34/link.sh'
    for f,h in [(archive,ARCHIVE),(frozen,TARGET),(checkapps,APPS),(linker,LINK)]:
        require(sha(f)==h,'unexpected input '+str(f))
    source=HERE/'KernelCheck.lean'
    ast=''.join('  '+r+'\n' for r in frozen.read_text().splitlines())
    require(source.read_text().count('def target : Expr :=\n'+ast)==1,'changed target expression')
    work=out/'tmp'
    inputs={str(f):sha(f) for f in [compiler,HERE/'pack.py',HERE/'roundtrip.py',HERE/'Control.lean',source,Path(__file__).resolve()]}
    inputs.update({str(archive):ARCHIVE,str(frozen):TARGET,str(checkapps):APPS,str(linker):LINK})
    for file in (tool/'lib/lean').glob('libleanshared.*'):
        inputs[str(file)]=sha(file)
    sysenv=dict(os.environ,LEAN_PATH=str(out),LEAN_SYSROOT=str(tool),TMPDIR=str(work),
                PATH=str(tool/'bin')+os.pathsep+os.environ['PATH'],LEAN_NUM_THREADS='1')
    version=subprocess.check_output([compiler,'--version'],text=True,env=sysenv).strip()
    require('version 4.33.1,' in version and LEAN in version,version)
    key=uuid.uuid4().hex
    nice=shutil.which('nice') or '/usr/bin/nice'
    py=[sys.executable,'-IB']
    lean=[compiler,'-j1','-DautoImplicit=false','-R',HERE]
    def save(name,obj):
        with (out/(name+'.json')).open('x') as f:
            json.dump(dict(id=key,**obj),f,indent=2)
            f.write('\n')
    def record(phase,**values):
        with (out/'run.jsonl').open('a') as f:
            print(json.dumps(dict(id=key,time=stamp(),phase=phase,**values)),file=f)
    plan=[]
    def step(name,cmd,products=()):
        plan.append((name,list(map(str,[nice,'-n','16',*cmd])),list(map(str,products))))
    pack=out/'full.pack'
    c=out/'KernelCheck.c'
    exe=out/'kernel-check'
    step('control',[*lean,'--run',HERE/'Control.lean'])
    step('compile',[*lean,'-c',c,source],[c])
    step('link',['/bin/sh',linker,tool,c,exe],[exe])
    step('pack',[*py,HERE/'pack.py',archive,pack],[pack])
    step('roundtrip',[*py,HERE/'roundtrip.py',archive,pack])
    # macOS can deny changes to Python's own stack. Use the child shell only.
    soft,hard=resource.getrlimit(resource.RLIMIT_STACK)
    launch=[]
    if sys.platform=='darwin' or (soft!=resource.RLIM_INFINITY and soft<65520*1024):
        size=65520 if hard==resource.RLIM_INFINITY else min(65520,hard//1024)
        launch=['/bin/sh','-c','ulimit -S -s "$1" && shift && exec "$@"','stack',size]
    step('kernel',[*launch,exe,pack])
    out.mkdir()
    work.mkdir()
    save('intent',dict(purpose='Trust-zero replay of the frozen single-root proof in native Lean 4.33.1',
          cwd=str(out),inputs=inputs,commands=plan,version=version,free=shutil.disk_usage(out).free,
          preparation=args.prepare_only,proof_sha256=PROOF))
    if args.prepare_only:return
    save('start',dict(pid=os.getpid(),started=stamp()))
    code=1
    try:
        for name,cmd,products in plan:
            dest=out/(name+'.txt');err=out/(name+'.err')
            jobs=subprocess.check_output(['ps','-axo','pid,ppid,comm'],text=True)
            free=shutil.disk_usage(out).free
            record('preflight',job=name,free=free,load=os.getloadavg(),log=str(dest),errors=str(err),
                  related=[s for s in jobs.splitlines() if s.endswith(('lean','nanoda_bin','kernel-check','zstd'))])
            require(free>(1<<30),'insufficient free disk')
            if name in ('roundtrip','kernel'):require(sha(pack)==PACK,'packed proof changed')
            print(stamp(),name,flush=True)
            with dest.open('xb') as log,err.open('xb') as errors:
                proc=subprocess.Popen(cmd,env=sysenv,cwd=out,stdout=log,stderr=errors)
                record('start',job=name,pid=proc.pid)
                rc=proc.wait()
            record('end',job=name,pid=proc.pid,exit=rc,stdout=sha(dest),stderr=sha(err),
                   outputs={f:sha(Path(f)) for f in products if Path(f).is_file()})
            require(rc==0,f'{name} failed, see {err} and {dest}')
            require(all(Path(f).is_file() for f in products),f'{name} missing output')
            if name=='pack':require(sha(pack)==PACK,'packed digest mismatch')
            if name in ('pack','roundtrip','control','kernel'):
                require(sha(dest)==sha(HERE/'evidence'/dest.name),f'{name} transcript mismatch')
        text=(out/'kernel.txt').read_text()
        require(text.endswith('ACCEPT trust=0 axioms=3 constants=244915\n'),'missing kernel acceptance')
        require(text.count(checkapps.read_text())==1,'native proof applications do not match')
        require(PROOF in (out/'roundtrip.txt').read_text(),'uncompressed digest missing')
        code=0
    finally:
        save('end',dict(pid=os.getpid(),ended=stamp(),exit=code,run_sha256=sha(out/'run.jsonl')))
    print('ACCEPT trust=0 axioms=3 constants=244915')
if __name__=='__main__':main()
