"""Direct source replay. Requires Python 3.11+, Lean 4.34.1 and the pinned Mathlib in LEAN_PATH."""
import argparse, concurrent.futures, datetime, hashlib, json, os, re, shutil, subprocess, sys, time
from pathlib import Path
p=argparse.ArgumentParser()
p.add_argument('--jobs',type=int,default=2)
p.add_argument('--build',type=Path,default=Path('.direct'))
p.add_argument('--one-file',action='store_true',help='Use OneFile.lean in place of the modular application')
p.add_argument('--reuse-oai',type=Path,help='Directory containing already built OAI, for a quick check of only the application')
p.add_argument('--verify-only',action='store_true')
args=p.parse_args()
os.umask(0o077)
root=Path(__file__).resolve().parent
def require(test,message):
    if not test:raise SystemExit(message)
def digest(path):
    with path.open("rb") as f:return hashlib.file_digest(f,'sha256').hexdigest()
def now():return datetime.datetime.now(datetime.timezone.utc).isoformat(timespec="seconds")
for line in (root/'SHA256SUMS').read_text().splitlines():
    h,f=line.split('  ',1)
    require((root/f).resolve().is_relative_to(root) and digest(root/f)==h,'Unexpected file '+f)
db=json.loads((root/'closure.json').read_text())
info=json.loads((root/'contents.json').read_text())
require(db['pin']==info['pin']=='0a7d702ba75db81ba09de7600adeefcd637588c1','wrong source pin')
require(len(db['modules'])==646 and info['lean']=='4.34.1','wrong closure metadata')
def rel(m):return Path(*m.split('.'))
def source(m):return rel(m).with_suffix('.lean')
deps={m:{n for n in row['imports'] if n.startswith("OAI.")} for m,row in db['modules'].items()}
for m,row in db['modules'].items():
    data=(root/source(m)).read_bytes()
    require(hashlib.sha256(data).hexdigest()==row['sha256'] and
      hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()==row['git'], 'Wrong blob for '+m)
    require(deps[m]<=deps.keys(),'missing imports for '+m)
loc=info["core"]+info["additional"]
for m in loc+['OneFile']:
    deps[m]={n for n in re.findall(r'^import (\S+)',(root/source(m)).read_text(),re.M) if n.startswith(('OAI.','Gap','Moving'))}
    require(deps[m]<=deps.keys(),'missing imports for '+m)
print('Checked sources and pins,',len(db['modules']),'OpenAI modules,',len(loc),'local modules',flush=True)
if args.verify_only:sys.exit(0)
require(1<=args.jobs<=32,'invalid job count')
lean=shutil.which('lean')
require(lean,'need lean in PATH')
version=subprocess.check_output([lean,'--version'],text=True)
require('version 4.34.1,' in version,version)
print(now(),version.strip(),flush=True)
out=args.build.resolve()
out.mkdir(parents=True,exist_ok=True)
require(not any(out.iterdir()),'Use an empty build directory or choose --build with a new directory')
logs=out/'records'
logs.mkdir()
if args.reuse_oai:
    ext=args.reuse_oai.resolve()/'OAI'
    require(ext.is_dir(),'Expected OAI under --reuse-oai path')
    (out/'OAI').symlink_to(ext,target_is_directory=True)
    require(all((out/rel(m).with_suffix('.olean')).is_file() for m in db['modules']),'Incomplete OAI artifacts')
    print('Reusing OAI, no upstream source rebuild in this run',flush=True)
# Keep the build distinct from later replay, with no ambient local gap artifacts.
path=[str(Path(s).resolve()) for s in os.environ.get("LEAN_PATH","").split(os.pathsep) if s]
require(any((Path(d)/'Mathlib/Data/Nat/PrimeFin.olean').is_file() for d in path),'Pinned Mathlib modules needed in LEAN_PATH')
path=[s for s in path if not (Path(s)/'GapBase.olean').exists() and not (Path(s)/'OAI').is_dir()]
os.environ["LEAN_PATH"]=os.pathsep.join([str(out)]+path)
def build(m):
    output=out/rel(m).with_suffix('.olean')
    output.parent.mkdir(parents=True,exist_ok=True)
    log=logs/(m+'.log')
    cmd=[lean,'-j2','-DautoImplicit=false','-o',str(output),str(source(m))]
    start=time.monotonic()
    with log.open('wb') as f:r=subprocess.run(cmd,cwd=root,stdout=f,stderr=subprocess.STDOUT)
    message=log.read_text()
    if r.returncode or 'sorryAx' in message or "declaration uses 'sorry'" in message:
        raise RuntimeError(m+'\n'+message[-2000:])
    inventories=re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",message)
    for th,ax in inventories:
        require({a.strip() for a in ax.split(',')}<={'propext','Classical.choice','Quot.sound'},'disallowed axioms '+th)
    if m in {'OneFile','GapStrong','GapCertified','GapFullCheck','MovingClosed','GapDegreeClosed'}:
        expected={'GapCertified':'Gap364.certified','GapFullCheck':'Gap364.full_check',
                  'MovingClosed':'Gap364.Moving.strong','GapDegreeClosed':'Gap364.Degree.eventual'}.get(
                    m,'Erdos364.erdos_364.variants.strong')
        require(expected in dict(inventories),'No inventory for '+expected)
        require({a.strip() for a in dict(inventories)[expected].split(',')}=={'propext','Classical.choice','Quot.sound'},'unexpected final axiom inventory '+expected)
        print(message[-1200:],flush=True)
    result={'module':m,'time':now(),'seconds':round(time.monotonic()-start,2),
            'source_sha256':digest(root/source(m)),'olean_sha256':digest(output),'exit':r.returncode}
    (logs/(m+'.json')).write_text(json.dumps(result,indent=2)+'\n')
    return result
done=set(db['modules']) if args.reuse_oai else set()
plan=set(db['modules'])|set(['OneFile'] if args.one_file else loc)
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

