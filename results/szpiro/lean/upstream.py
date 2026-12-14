"""Rebuild ClassicalABC with read-only Mathlib. Adapted from ../lean/run.py."""
import argparse, concurrent.futures, datetime, hashlib, json, os, re, shutil, subprocess, sys, time
from pathlib import Path
PIN = '0a7d702ba75db81ba09de7600adeefcd637588c1'
ENTRY = 'OAI.NumberTheory.ABC.Main'
p = argparse.ArgumentParser(description=__doc__)
p.add_argument('repo', type=Path)
p.add_argument('out', type=Path)
p.add_argument('--jobs', type=int, default=2)
p.add_argument('--inventory', action='store_true')
args = p.parse_args()
os.umask(0o077)
root = args.repo.resolve() / 'lean'
def require(test,message):
    if not test:raise SystemExit(message)
def digest(path):
    with path.open("rb") as f:return hashlib.file_digest(f,'sha256').hexdigest()
def now():return datetime.datetime.now(datetime.timezone.utc).isoformat(timespec="seconds")
def rel(m):return Path(*m.split('.'))
def source(m):return rel(m).with_suffix('.lean')
tree = subprocess.check_output(
    ['git', '-C', str(root.parent), 'ls-tree', '-r', PIN + ':lean/OAI'], text=True,
    env=dict(os.environ, GIT_NO_LAZY_FETCH='1'))
blobs = {'OAI/' + line.split('\t')[1]: line.split()[2] for line in tree.splitlines()}
todo, modules = [ENTRY], {}
batch = subprocess.Popen(['git','--no-lazy-fetch','-C',str(root.parent),'cat-file','--batch'],
                         stdin=subprocess.PIPE,stdout=subprocess.PIPE)
out = args.out.resolve()
root = out/'src'
if not args.inventory:
    root.mkdir(parents=True,exist_ok=False)
while todo:
    m = todo.pop()
    if m in modules:
        continue
    batch.stdin.write((blobs[str(source(m))]+'\n').encode())
    batch.stdin.flush()
    header = batch.stdout.readline().split()
    require(len(header)==3 and header[1]==b'blob', f'missing git blob for {m}')
    data = batch.stdout.read(int(header[2]))
    require(batch.stdout.read(1)==b'\n', 'bad git output')
    if not args.inventory:
        (root/source(m)).parent.mkdir(parents=True,exist_ok=True)
        (root/source(m)).write_bytes(data)
    obj = hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest()
    require(obj == blobs[str(source(m))], f'wrong source {m}')
    imports = re.findall(r'^(?:public )?import (?:all )?(\S+)', data.decode(), re.M)
    modules[m] = dict(git=obj, sha256=hashlib.sha256(data).hexdigest(), imports=imports)
    todo.extend(i for i in imports if i.startswith('OAI.'))
batch.stdin.close()
require(batch.wait()==0,'git failed')
require(len(modules) == 507, f'unexpected closure size {len(modules)}')
raw = json.dumps(dict(pin=PIN,modules=modules),sort_keys=True,indent=2)+'\n'
print(now(), len(modules), 'inventory', hashlib.sha256(raw.encode()).hexdigest(), flush=True)
if args.inventory:
    sys.exit(0)
deps = {m:{i for i in row['imports'] if i in modules} for m,row in modules.items()}
require(1 <= args.jobs <= 8,'invalid job count')
lean = shutil.which('lean')
version = subprocess.check_output([lean,'--version'], text=True).strip()
require('version 4.34.1,' in version and '5045d00564' in version,version)
logs = out/'records'
logs.mkdir()
libs = [Path(s).resolve() for s in os.environ['ML_PATH'].split(os.pathsep) if s]
require(any((s/'Mathlib/Data/Nat/PrimeFin.olean').is_file() for s in libs),'need Mathlib')
require(not any((s/'OAI').exists() for s in libs),'ML_PATH must exclude OAI')
os.environ['LEAN_PATH'] = os.pathsep.join(map(str,[out,*libs]))
os.environ['LEAN_NUM_THREADS'] = '1'
run = dict(start=now(), cwd=str(root), out=str(out), lean=lean, version=version,
           lean_path=os.environ['LEAN_PATH'], entry=ENTRY, jobs=args.jobs, pid=os.getpid(), pin=PIN)
(out/'run.json').write_text(json.dumps(run,indent=2)+'\n')
(out/'closure.json').write_text(raw)
def build(m):
    output=out/rel(m).with_suffix('.olean')
    output.parent.mkdir(parents=True,exist_ok=True)
    log=logs/(m+'.log')
    cmd=[lean,'-j1','-DautoImplicit=false','-o',str(output),str(source(m))]
    start=time.monotonic()
    with log.open('wb') as f:r=subprocess.run(cmd,cwd=root,stdout=f,stderr=subprocess.STDOUT)
    message=log.read_text()
    if r.returncode or 'sorryAx' in message or "declaration uses 'sorry'" in message:
        raise RuntimeError(m+'\n'+message[-2000:])

    require(digest(root/source(m)) == modules[m]['sha256'], 'changed source '+m)
    result={'module':m,'time':now(),'seconds':round(time.monotonic()-start,2),
            'source_sha256':digest(root/source(m)),'olean_sha256':digest(output),'exit':r.returncode}
    (logs/(m+'.json')).write_text(json.dumps(result,indent=2)+'\n')
    return result

done=set()
plan=set(modules)
pending=plan-done
active={}
with concurrent.futures.ThreadPoolExecutor(max_workers=args.jobs) as pool:
    while pending or active:
        ready=sorted(m for m in pending if deps[m]<=done)
        for m in ready[:args.jobs-len(active)]:
            pending.remove(m)
            active[pool.submit(build,m)]=m
        require(active,'stalled dependency graph')
        for job in concurrent.futures.wait(active,return_when=concurrent.futures.FIRST_COMPLETED).done:
            m=active.pop(job)
            rec=job.result()
            done.add(m)
            print(rec['time'],f'{len(done)}/{len(plan)}',m,rec['seconds'],flush=True)
require(plan==done,'missing builds')
print('PASS',len(done),'modules in plan,',len(list(logs.glob('*.json'))),'compiled here')


run.update(end=now(),completed=len(done),entry_sha256=digest(out/rel(ENTRY).with_suffix('.olean')))
(out/'complete.json').write_text(json.dumps(run,indent=2)+'\n')
