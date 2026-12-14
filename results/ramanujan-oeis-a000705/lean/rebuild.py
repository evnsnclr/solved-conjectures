"""Compile the selected OpenAI graph in a new output directory, from this source tree.
Set PATH and LEAN_PATH for Lean and Mathlib first. Optional --selection is a JSON array
of module names, whose dependencies will be included. Default builds the full set.
"""
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
from datetime import datetime, timezone
import argparse, os, sys, json, shutil, hashlib, subprocess
from functools import cache
if not __debug__:raise SystemExit("Run without optimization")
def sha(p):
    with p.open('rb') as fp:return hashlib.file_digest(fp,'sha256').hexdigest()
def save(path,value):
    with path.open('x') as fp:json.dump(value,fp,indent=1,sort_keys=True);fp.write('\n')
def stamp():return datetime.now(timezone.utc).isoformat()
def path(m):return Path(*m.split('.'))
parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument('--selection', type=Path)
parser.add_argument('--out',required=True,type=Path)
parser.add_argument('--workers',type=int,default=1)
parser.add_argument('--reserve-gb',type=int,default=2)
a=parser.parse_args()
base=Path(__file__).resolve().parent
tool=Path(shutil.which('lean')).resolve()
dest=a.out.resolve()
dest.mkdir(parents=True,exist_ok=False)
log=dest/'records'
log.mkdir()
os.environ['LEAN_PATH']=str(dest)+os.pathsep+os.environ['LEAN_PATH']
os.environ['LEAN_SRC_PATH']=str(base)+os.pathsep+os.environ.get('LEAN_SRC_PATH','')
version=subprocess.check_output([tool,'--version'],text=True)
assert 'version 4.34.1' in version,version
db=json.loads((base/'selected.json').read_text())['modules']
deps={}
def visit(mod):
    if mod in deps:return
    rec=db[mod]
    assert mod.startswith('OAI.') and all(s.isidentifier() for s in mod.split('.'))
    assert sha((base/path(mod)).with_suffix('.lean'))==rec['sha256']
    deps[mod]=set(n for n in rec['imports'] if n.startswith('OAI.'))
    for n in deps[mod]:visit(n)
for mod in (json.loads(a.selection.read_text()) if a.selection else db):visit(mod)
print(stamp(),len(deps),'verified modules',version,flush=True)
save(log/'graph.json',dict(cwd=str(base),destination=str(dest),lean=str(tool),tool_sha256=sha(tool),
     version=version,lean_path=os.environ['LEAN_PATH'],dependencies={m:sorted(d) for m,d in deps.items()}))
def make(n):
    out=(dest/path(n)).with_suffix('.olean')
    out.parent.mkdir(exist_ok=True,parents=True)
    cmd=[str(tool),'-j2','-DautoImplicit=false','-o',str(out),str(path(n).with_suffix('.lean'))]
    info=dict(start=stamp(),module=n,cmd=cmd,source=db[n]['sha256'])
    save(log/(n+'.start.json'),info)
    logfile=log/(n+'.log')
    with logfile.open('xb') as f:
        code=subprocess.run(cmd,cwd=base,stdout=f,stderr=subprocess.STDOUT).returncode
    info.update(end=stamp(),code=code,log=sha(logfile))
    if code==0:
        assert out.is_file()
        info.update(artifacts={p.name:sha(p) for p in out.parent.glob(out.stem+'.*') if p.is_file()})
    save(log/(n+'.json'),info)
    if code:print(logfile.read_text()[:1000],flush=True)
    return code
@cache
def depth(n):return 1+max((depth(m) for m in deps if n in deps[m]),default=0)
pending=set(deps)
done={}
failed=[]
active={}
with ThreadPoolExecutor(max_workers=a.workers) as pool:
    while active or pending:
        if not failed and shutil.disk_usage(dest).free>a.reserve_gb*2**30:
            ready=sorted([n for n in pending if all(m in done for m in deps[n])],key=lambda n:(-depth(n),n))
            for n in ready[:a.workers-len(active)]:
                pending.remove(n)
                active[pool.submit(make,n)]=n
        if not active:break
        for task in wait(active,return_when=FIRST_COMPLETED).done:
            n=active.pop(task)
            code=task.result()
            if code:failed.append(n)
            else:done[n]=sha(log/(n+'.json'))
            print(stamp(),n,'exit',code,'complete',len(done),'of',len(deps),flush=True)
save(log/'result.json',dict(done=done,failed=failed,pending=sorted(pending)))
sys.exit(1 if failed or pending else 0)
