#!/usr/bin/env python3
"""Build the exact upstream Tarski import graph from a pinned, read-only git cache.

Run from a writeable standalone workspace. No Lake commands or network access.
Input flags are --fc and --lean. Outputs stay under --out (default build/upstream).
"""
import argparse, datetime as dt, hashlib, json, os
from pathlib import Path
import re, shutil, subprocess, sys, time, uuid

PIN = '9097e2f90e66d2f6244209cb1c07f7120d17ec53'
ROOT = 'FormalConjectures.Wikipedia.TarskiExponentialFunctionProblem'
TARGET = 'cee8fb2a2eca8d675d78c2735529904ca56a29f6c8ae0bda374db71a0ae808a3'
LIMIT = 1536 * 1024**2
DRIVER = Path(__file__).resolve()
GITENV = dict(os.environ, GIT_OPTIONAL_LOCKS='0', GIT_NO_LAZY_FETCH='1',
              GIT_NO_REPLACE_OBJECTS='1', GIT_TERMINAL_PROMPT='0',
              GIT_ALLOW_PROTOCOL='file')
MOD = re.compile(r'(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?([.a-zA-Z0-9_«»]+)')
COMMAND = re.compile(r'^(?:\[.*?\]\s*)?(?:private\s+)?(?:meta\s+)?(?:initialize|builtin_initialize|run_cmd|elab |syntax |macro |dsimproc |#eval|run_meta|run_tac|#run|#exit|#compile)')
REVIEW = re.compile(r'(?<!\w)(?:unsafe\b|IO\.|[A-Za-z.]*evalExpr\b|#eval\b|run_cmd\b)')
BLOCK = re.compile(r'(?<!\w)(?:IO\.(?!(?:getNumHeartbeats|Ref|mkRef)\b)|BaseIO\b|liftIO\b|'
                   r'System\.|loadDynlib|loadPlugin|run_meta\b|run_tac\b|include_str\b|'
                   r'#(?:run|exit|compile)\b|extern\b|implemented_by\b|native_decide\b)')
REVIEWED = {'FormalConjecturesForMathlib.Data.Nat.Full',
            'FormalConjecturesForMathlib.Tactic.Linter.Term',
            'FormalConjecturesUtil.Attributes.AMS',
            'FormalConjecturesUtil.Attributes.Basic',
            'FormalConjecturesUtil.Linters.CopyrightLinter',
            'FormalConjecturesUtil.Linters.ImportLinter',
            'FormalConjecturesUtil.Linters.ModuleDocstringLinter'}

def utc():
    return dt.datetime.now(dt.timezone.utc).isoformat()

def require(ok, message):
    if not ok:
        raise RuntimeError(message)

def digest(raw):
    return hashlib.sha256(raw).hexdigest()

def sha(path):
    return digest(Path(path).read_bytes())

def write(path, value):
    raw = (json.dumps(value, indent=2, ensure_ascii=False, sort_keys=True) + '\n').encode()
    with path.open('xb') as f:
        f.write(raw)

def read(path):
    return json.loads(path.read_bytes())

def capture(cmd, **kw):
    return subprocess.check_output(cmd, stdin=subprocess.DEVNULL, **kw)

def git(repo, *args):
    return capture(['git', '-C', str(repo), *args],env=GITENV)

def status(out):
    active = capture(['ps','-A','-o','pid,ppid,time,stat,comm']).decode().splitlines()
    total = sum(p.stat().st_blocks*512 for p in out.rglob('*') if p.is_file())
    return {'utc':utc(),'load':os.getloadavg(),'free':shutil.disk_usage(out).free,
            'used':total,'active':[s for s in active if re.search(r'(?:lean|lake|leanchecker|nanoda_bin)$',s)]}

def check_space(st):
    require(st['free'] > 4*1024**3, 'free-space reserve reached')
    require(st['used'] < LIMIT - 64 * 1024**2, '1.5 GiB build budget nearly reached')

def file_name(name):
    return name.replace('«','').replace('»','').replace('.','/')+'.lean'

def commands(data):
    # This pin uses one import per header line. Strip nested comments, retaining line numbers.
    level = 0
    for i,line in enumerate(data.decode().splitlines(),1):
        out = ''
        j = 0
        while j < len(line):
            pair = line[j:j+2]
            if not level and pair == '--':
                break
            if pair == '/-':
                level += 1
                j += 2
            elif level and pair == '-/':
                level -= 1
                j += 2
            else:
                if not level:
                    out += line[j]
                j += 1
        if out.strip():
            yield i,out.strip()

def scan(fc):
    projected, modules, visiting = {}, {}, set()
    def get(name):
        p = file_name(name)
        if name in modules:
            return
        require(name not in visiting, 'cycle '+name)
        visiting.add(name)
        raw = git(fc, 'show','--no-ext-diff', PIN+':'+p)
        projected[p] = raw
        if name == ROOT:
            require(digest(raw) == TARGET, 'root source mismatch')
        imports, checks = [], []
        header = True
        for i,s in commands(raw):
            if header and s in {'module','prelude'}:
                continue
            m = MOD.fullmatch(s)
            if m and header:
                dep = m[1].replace('«','').replace('»','')
                prefix = dep.split('.')[0]
                if prefix in {'FormalConjecturesForMathlib','FormalConjecturesUtil','FormalConjectures'}:
                    get(dep)
                else:
                    require(prefix in {'Init','Lean','Mathlib','Qq','Batteries'}, 'unrecognized import '+s)
                imports.append(dep)
                continue
            require(not re.match(r'(?:(?:meta|public)\s+)*import\s+',s), f'check header {p}:{i} {s}')
            header = False
            if COMMAND.search(s) or REVIEW.search(s):
                checks.append([i,s])
            if name=='FormalConjecturesUtil.Linters.ImportLinter' and i==102 and 'native_decide' in s:
                # The exact pinned line ends the warning text of the import linter.
                continue
            require(not BLOCK.search(s), f'check directive {p}:{i} {s}')
            require(not REVIEW.search(s) or name in REVIEWED, f'unreviewed {p}:{i} {s}')
        visiting.remove(name)
        modules[name] = dict(file=p,imports=imports,sha256=digest(raw),directives=checks,
                             git_blob=hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\x00'+raw).hexdigest())
    get(ROOT)
    return projected, modules

def inspect(fc,lean):
    rev = git(fc,'rev-parse',PIN+'^{commit}').decode().strip()
    require(rev == PIN, 'wrong Formal Conjectures object')
    inputs = {s:git(fc,'show','--no-ext-diff',PIN+':'+s)
              for s in ('lean-toolchain','lake-manifest.json','lakefile.toml')}
    tool = capture([str(lean),'--version']).decode().strip()
    require('version 4.33.1,' in tool and inputs['lean-toolchain'].strip()==b'leanprover/lean4:v4.33.1',
            'expected Lean 4.33.1')
    dep_dirs = []
    pins = {}
    for pack in json.loads(inputs['lake-manifest.json'])['packages']:
        name = pack['name']
        pkg = fc/'.lake/packages'/name
        actual = git(pkg,'rev-parse','HEAD').decode().strip()
        require(actual == pack['rev'], f'cache revision mismatch {name}: {actual}')
        pins[name] = actual
        lib = pkg/'.lake/build/lib/lean'
        if lib.is_dir():
            dep_dirs.append(lib)
    require(pins.get('mathlib') == '0df444a360eaa60ab8c11dca51a86af692955474', 'unexpected Mathlib')
    projected, modules = scan(fc)
    inputs.update(projected)
    summary = dict(root=ROOT,commit=PIN,dependencies=pins,
                   toolchain=tool,compiler_sha256=sha(lean),source_sha256={p:digest(b) for p,b in inputs.items()},
                   order=list(modules),modules=modules)
    return inputs,summary,dep_dirs

def prepare(out,fc,lean):
    out.mkdir(parents=True,exist_ok=True)
    state = status(out)
    check_space(state)
    inputs,info,libs = inspect(fc,lean)
    src = out/'src'
    lib = out/'lib/lean'
    lib.mkdir(parents=True,exist_ok=True)
    for p,raw in inputs.items():
        dest=src/p
        dest.parent.mkdir(parents=True,exist_ok=True)
        if not dest.exists():
            with dest.open('xb') as f: f.write(raw)
        require(sha(dest)==info['source_sha256'][p], f'projected file mismatch {dest}')
    manifest=out/'pins.json'
    if not manifest.exists():
        write(manifest,info)
    require(read(manifest)==info,'pinned source or tool metadata changed')
    return info,libs

def arguments():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('stage',choices=('inspect','build','compare'))
    parser.add_argument('--fc',type=Path,required=True)
    parser.add_argument('--lean',type=Path,required=True)
    parser.add_argument('--out',type=Path,default=Path('build/upstream'))
    return parser.parse_args()

def outputs(obj):
    return {str(p):sha(p) for p in [obj,obj.with_suffix('.ir'),Path(str(obj)+'.server'),
                                   Path(str(obj)+'.private')] if p.exists()}

def prior(path):
    require((path/'done.json').is_file(),f'unresolved run {path}')
    p,s,d=[read(path/(x+'.json')) for x in ('plan','started','done')]
    require(all(s[k]==v for k,v in p.items()) and all(d[k]==v for k,v in s.items()),
            f'identity mismatch {path}')
    require(sha(path/'log')==d['log_sha256'],f'log mismatch {path}')
    return d

def task(out,name,obj,plan,env):
    stem = out/'runs'/name
    stem.mkdir(parents=True,exist_ok=True)
    for prev in sorted(stem.iterdir()):
        d = prior(prev)
        if d['exit'] != 0:
            require(not d['hashes'],f'failed run left partial products, inspect {prev}')
            continue
        if any(d[k]!=v for k,v in plan.items()):
            require(obj is None,'different prior inputs, use clean --out')
            continue
        require(obj is None or (obj.exists() and outputs(obj)==d['hashes']),f'output mismatch {prev}')
        return d
    require(obj is None or not outputs(obj),'untracked output '+str(obj))
    state=status(out)
    check_space(state)
    uid=str(uuid.uuid4())
    run=stem/uid
    run.mkdir()
    p=dict(plan,id=uid,job=name,driver=sha(DRIVER),preflight=state,
           log=str(run/'log'),cwd=str(Path.cwd()),driver_pid=os.getpid())
    write(run/'plan.json',p)
    with (run/'log').open('xb') as log:
        child=subprocess.Popen(p['cmd'],env=env,stdin=subprocess.DEVNULL,
                               stdout=log,stderr=subprocess.STDOUT)
        p.update(start=utc(),pid=child.pid)
        write(run/'started.json',p)
        t=time.monotonic()
        rc=child.wait()
    p.update(exit=rc,end=utc(),seconds=round(time.monotonic()-t,3),
             hashes=outputs(obj) if obj else {},log_sha256=sha(run/'log'))
    write(run/'done.json',p)
    d=prior(run)
    if rc != 0:
        print((run/'log').read_text()[-2300:],flush=True)
    require(rc==0 and (obj is None or (obj.exists() and d['hashes']==outputs(obj))),
            'failure or missing output '+str(run))
    return d

def run():
    args=arguments()
    out=args.out.resolve()
    fc=args.fc.resolve()
    lean=args.lean.resolve()
    out.mkdir(parents=True,exist_ok=True)
    import fcntl
    lock=(out/'driver.lock').open('a')
    fcntl.flock(lock,fcntl.LOCK_EX|fcntl.LOCK_NB)
    src=out/'src'
    lib=out/'lib/lean'
    uid=str(uuid.uuid4())
    batch=out/'jobs'/uid
    batch.mkdir(parents=True)
    stage=args.stage
    plan={'id':uid,'stage':stage,'cwd':str(Path.cwd()),'command':[sys.executable,*sys.argv],
          'driver_sha256':sha(DRIVER),'source':str(fc),'revision':PIN,
          'lean':str(lean),'output':str(out),'purpose':'Build the exact FC Tarski dependency closure and compare the literal admitted statement',
          'state':status(out)}
    write(batch/'plan.json',plan)
    plan.update(pid=os.getpid(),start=utc())
    write(batch/'started.json',plan)
    print(uid,stage,plan['start'],flush=True)
    result={}
    try:
        info,libs=prepare(out,fc,lean)
        pins=sha(out/'pins.json')
        print(len(info['order']),'modules',len(libs),'dependency paths',pins,flush=True)
        if stage!='inspect':
            env={'HOME':str(out),'PATH':str(lean.parent)+os.pathsep+os.defpath,
                 'LEAN_PATH':os.pathsep.join(map(str,[lib,*libs])),
                 'TMPDIR':str(out/'tmp'),'LANG':'en_US.UTF-8'}
            (out/'tmp').mkdir(exist_ok=True)
            common=['nice','-n','15',str(lean),'-j2','-DautoImplicit=false',
                    '-DrelaxedAutoImplicit=false','-Dpp.unicode.fun=true']
            for j,name in enumerate(info['order'],1):
                module=info['modules'][name]
                inp=src/module['file']
                obj=(lib/module['file']).with_suffix('.olean')
                obj.parent.mkdir(parents=True,exist_ok=True)
                require(sha(inp)==module['sha256'],'module changed '+name)
                inputs={str(inp):module['sha256'],str(out/'pins.json'):pins}
                for dep in module['imports']:
                    if dep in info['modules']:
                        inputs.update(result[dep]['hashes'])
                cmd=common+['-R',str(src),'-o',str(obj),str(inp)]
                rp={'purpose':'Original unedited upstream module '+name,'source':str(inp),
                    'output':str(obj),'cmd':cmd,'env':env,'inputs':inputs}
                if stage=='compare':
                    require(obj.exists(),'build must finish before comparison')
                x=task(out,name,obj,rp,env)
                result[name]={k:x[k] for k in ['id','seconds','hashes','log_sha256']}
                if j<=4 or j%10==0 or j==len(info['order']):
                    print(j,name,utc(),x['seconds'],flush=True)
            if stage=='compare':
                probe=DRIVER.with_name('Compare.lean')
                inputs={str(probe):sha(probe),str(out/'pins.json'):pins,**result[ROOT]['hashes']}
                cmd=common+['-R',str(probe.parent),str(probe)]
                rp={'purpose':'Inspect root type only, retaining the original upstream sorry proofs',
                    'source':str(probe),'output':'log','cmd':cmd,'env':env,'inputs':inputs}
                x=task(out,'Compare',None,rp,env)
                result['Compare']={k:x[k] for k in ['id','seconds','hashes','log_sha256']}
                print(Path(x['log']).read_text())
        plan.update(exit=0)
    except BaseException as err:
        plan.update(exit=1,error=str(err))
        raise
    finally:
        plan.update(end=utc(),results=result,final_state=status(out))
        write(batch/'done.json',plan)
        print(uid,plan['end'],'exit',plan['exit'],'finished',len(result),flush=True)

if __name__ == '__main__':
    run()
