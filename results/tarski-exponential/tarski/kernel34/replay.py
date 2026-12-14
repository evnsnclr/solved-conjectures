"""Re-create and check the complete standalone Tarski proof in Lean 4.34.1.

Python 3.11+, zstd, native Lean 4.34.1 prefix, and a fresh output directory.
The plain MIT input may be supplied instead of the compressed archive.
"""
from argparse import ArgumentParser
from datetime import datetime,timezone
from pathlib import Path
import hashlib,json,os,resource,shutil,subprocess,sys,uuid

HERE=Path(__file__).resolve().parent
ARCHIVE='2eccf6d224366d322ffcb03bbfa776bd79e32ce6251ffd00d975449414fb704a'
PLAIN='b79c97f7d5e9717965b87f8d491e9661642ddad8f9949be8b7815ecffeb54556'
EXTENSION='778c38fae7259e879381e30c17a33b8a6c1f03d27b6dbf73d1d73bc59d63be2f'
PACK='e7ad046d6689d7e31d07cb572450c8cb790ed5bcc9e37a0bab768b9e58a37830'
LEAN='5045d0056413266e57c625dcd7c365b10e377c52'
TARGET='2210d466bfaa3b25ea8e8c5b7b1f3255803cd9067de988bd0550b353a16399bb'
def sha(f):
    with f.open('rb') as src:return hashlib.file_digest(src,'sha256').hexdigest()
def require(cond,msg):
    if not cond:raise RuntimeError(msg)
def stamp():
    return datetime.now(timezone.utc).isoformat()
def main():
    p=ArgumentParser()
    p.add_argument('prefix',type=Path,help='installation directory containing bin/lean')
    p.add_argument('solution',type=Path)
    p.add_argument('out',type=Path)
    p.add_argument('--root',type=Path,default=HERE.parent/'root')
    p.add_argument('--prepare-only',action='store_true')
    args=p.parse_args()
    tool,solution,out,root=map(Path.resolve,[args.prefix,args.solution,args.out,args.root])
    path=tool/'bin/lean'
    extension=root/'root-extension.ndjson.zst'
    frozen=root/'evidence/target.txt'
    require(sha(extension)==EXTENSION,'wrong extension')
    require(sha(frozen)==TARGET,'wrong target')
    source=HERE/'KernelCheck.lean'
    ast=''.join('  '+r+'\n' for r in frozen.read_text().splitlines())
    require(source.read_text().count('def target : Expr :=\n'+ast)==1,'target AST in checker')
    mit=sha(solution)
    require(mit in (PLAIN,ARCHIVE),'wrong MIT input')
    version=subprocess.check_output([path,'--version'],text=True).strip()
    require('version 4.34.1,' in version and LEAN in version,version)
    out.mkdir()
    (out/'tmp').mkdir()
    sysenv=dict(os.environ,LEAN_PATH=str(out),LEAN_SYSROOT=str(tool),TMPDIR=str(out/'tmp'),
                PATH=str(tool/'bin')+os.pathsep+os.environ['PATH'],LEAN_NUM_THREADS='2')
    key=uuid.uuid4().hex
    nice=shutil.which('nice') or '/usr/bin/nice'
    py=[sys.executable,'-IB']
    lean=[path,'-j1','-DautoImplicit=false','-R',HERE]
    inputs={str(f):sha(f) for f in (path,HERE/'link.sh',HERE/'pack.py',HERE/'roundtrip.py',
           HERE/'Control.lean',source,Path(__file__).resolve())}
    inputs.update({str(solution):mit,str(extension):EXTENSION,str(frozen):TARGET})
    def save(name,x):
        with (out/(name+'.json')).open('x') as f:
            json.dump(dict(id=key,**x),f,indent=2)
            f.write('\n')
    def record(stage,**values):
        with (out/'run.jsonl').open('a') as f:
            print(json.dumps(dict(id=key,time=stamp(),stage=stage,**values)),file=f)
    plan=[]
    def step(name,cmd,products=()):
        plan.append((name,list(map(str,[nice,'-n','14',*cmd])),list(map(str,products))))
    if mit==ARCHIVE:
        plain=out/'mit.ndjson'
        step('unpack-mit',['zstd','-d','-q',solution,'-o',plain],[plain])
    else:plain=solution
    suffix=out/'extension.ndjson'
    pack=out/'joint.pack'
    c=out/'KernelCheck.c'
    exe=out/'kernel-check'
    step('unpack-extension',['zstd','-d','-q',extension,'-o',suffix],[suffix])
    step('control',[*lean,'--run',HERE/'Control.lean'])
    step('compile',[*lean,'-c',c,source],[c])
    step('link',['sh',HERE/'link.sh',tool,c,exe],[exe])
    step('pack',[*py,HERE/'pack.py',plain,suffix,pack],[pack])
    step('roundtrip',[*py,HERE/'roundtrip.py',plain,suffix,pack])
    # On macOS Python can reject increasing its own thread stack even
    # within the hard limit. Change only the kernel process's soft limit.
    target_stack=65520*1024
    soft,hard=resource.getrlimit(resource.RLIMIT_STACK)
    launch=[]
    if soft!=resource.RLIM_INFINITY and soft<target_stack:
        kb=(target_stack if hard==resource.RLIM_INFINITY else min(target_stack,hard))//1024
        launch=['/bin/sh','-c','ulimit -S -s "$1" && shift && exec "$@"','stack',kb]
    step('kernel',[*launch,exe,pack])
    save('intent',dict(purpose='Trust-zero native 4.34.1 verification of the joint proof',
        cwd=str(out),inputs=inputs,commands=plan,version=version,free=shutil.disk_usage(out).free,
        preparation=args.prepare_only))
    if args.prepare_only:return
    save('start',dict(pid=os.getpid(),started=stamp()))
    code=1
    try:
        for name,cmd,products in plan:
            dest=out/(name+'.txt');err=out/(name+'.err')
            jobs=subprocess.check_output(['ps','-axo','pid,ppid,comm'],text=True)
            free=shutil.disk_usage(out).free
            record('preflight',job=name,free=free,load=os.getloadavg(),log=str(dest),errors=str(err),
                  related=[s for s in jobs.splitlines() if s.endswith(('lean','nanoda_bin','kernel-check'))])
            require(free>(2<<30),'insufficient free disk')
            if name=='kernel':require(sha(pack)==PACK,'packed data changed')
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
        require((out/'kernel.txt').read_text().endswith('ACCEPT trust=0 axioms=3 constants=184556\n'),
                'missing kernel result')
        code=0
    finally:
        save('end',dict(pid=os.getpid(),ended=stamp(),exit=code,run_sha256=sha(out/'run.jsonl')))
if __name__=='__main__':main()
