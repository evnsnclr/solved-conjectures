"""Offline Lean proof rebuild and empty kernel replay. Run without Python optimization.
Example: python3 -IB reproduce.py --mathlib /path/to/mathlib4 --out /new/directory
"""
from pathlib import Path as P
import argparse,datetime as dt,hashlib,json,os,re,shutil,subprocess as sp,sys,tomllib
if not __debug__:raise SystemExit('Assertions required')
os.umask(0o077)
def now():return dt.datetime.now(dt.timezone.utc).isoformat()
def sha(f):
    with P(f).open('rb') as h:return hashlib.file_digest(h,'sha256').hexdigest()
def read(f):return json.loads(f.read_bytes())
def save(f,data):
    with f.open('x') as h:json.dump(data,h,indent=2,sort_keys=True);h.write('\n')
def needs(pkg):return {x['name']:x['rev'] for x in read(pkg/'lake-manifest.json')['packages']}
parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument('--mathlib',type=P,required=True,help='prebuilt pinned Mathlib source directory with .lake packages')
parser.add_argument('--out',type=P,required=True,help='new work directory outside the source bundle')
parser.add_argument('--graph',type=P,help='optional read-only completed graph from rebuild.py, revalidated before use')
parser.add_argument('--workers',type=int,default=2)
parser.add_argument('--inspect',action='store_true',help='input audit only. Does not build or replay proofs')
a=parser.parse_args()
assert a.workers>0
src=P(__file__).resolve().parent
checks=src/'checks' if (src/'checks').is_dir() else src.parent/'checks'
dest=a.out.resolve()
ml=a.mathlib.resolve()
assert not dest.is_relative_to(src) and not dest.is_relative_to(ml)
assert not a.graph or not dest.is_relative_to(a.graph.resolve())
dest.mkdir(parents=True)
where=shutil.which('lean')
assert where,'Put Lean 4.34.1 on PATH first'
ver=sp.check_output([where,'--version'],cwd=src,text=True).strip()
assert 'version 4.34.1' in ver and '5045d0056413266e57c625dcd7c365b10e377c52' in ver
assert (src/'lean-toolchain').read_text().strip()=='leanprover/lean4:v4.34.1'
assert (src/'lean-toolchain').read_bytes()==(ml/'lean-toolchain').read_bytes()
if (src/'SHA256SUMS').exists():
    sums=(src/'SHA256SUMS').read_text().splitlines()
    assert len({z[66:] for z in sums})==len(sums)
    for line in sums:
        h,name=line.split('  ',1)
        p=src/name
        assert p.resolve().is_relative_to(src) and not p.is_symlink() and h==sha(p),name
    print('Matched',len(sums),'bundle entries')
db=read(src/'selected.json')
mods=db['modules']
assert db['revision']=='0a7d702ba75db81ba09de7600adeefcd637588c1' and len(mods)==800
for m,r in mods.items():
    assert m.startswith('OAI.') and all(x.isidentifier() for x in m.split('.'))
    p=src/P(m.replace('.','/')+'.lean')
    assert sha(p)==r['sha256']
    b=p.read_bytes()
    assert hashlib.sha1(b'blob '+str(len(b)).encode()+b'\x00'+b).hexdigest()==r['git']
assert len(list((src/'OAI').rglob('*.lean')))==800
pkg=needs(src)
rev=pkg.pop('mathlib')
assert rev==tomllib.loads((src/'lakefile.toml').read_text())['require'][0]['rev']=='d13f23b723b8a846827a245b89c10fc7d3f11612'
assert needs(ml)==pkg and len(pkg)==8
def location(p):return p/'.lake/build/lib/lean'
libs=[location(ml)]+[location(ml/'.lake/packages'/x) for x in sorted(pkg)]
assert (libs[0]/'Mathlib.olean').is_file()
# The build-tool-only Cli package can lack a .lake build. Lean resolves all actual imports.
assert all((ml/'.lake/packages'/n).is_dir() for n in pkg)
assert all(location(ml/'.lake/packages'/n).is_dir() for n in pkg if n!='Cli')
env=dict(os.environ)
env.update(LEAN_NUM_THREADS='2',LEAN_PATH=os.pathsep.join(map(str,libs)),LEAN_SRC_PATH=str(ml))
graph=a.graph.resolve() if a.graph else dest/'openai'
save(dest/'plan.json',dict(start=now(),cmd=sys.argv,inputs=str(src),toolchain=ver,mathlib=str(ml),
    mathlib_rev=rev,mathlib_object=sha(libs[0]/'Mathlib.olean'),search=env['LEAN_PATH'],graph=str(graph),
    cached=a.graph is not None,manifest=sha(src/'selected.json')))
def run(name,argv,cwd,stream=False):
    args=list(map(str,argv))
    print(now(),name,args,flush=True)
    start=now()
    save(dest/(name+'.start.json'),dict(start=start,cwd=str(cwd),cmd=args,path=env['LEAN_PATH']))
    log=dest/(name+'.log')
    with log.open('wb') as output:
        c=sp.Popen(args,env=env,cwd=cwd,stdout=output,stderr=sp.STDOUT)
        rc=c.wait()
    save(dest/(name+'.end.json'),dict(start=start,pid=c.pid,rc=rc,end=now(),log=sha(log)))
    if rc!=0 or stream:print(log.read_text()[-6500:],flush=True)
    if rc!=0:raise SystemExit(f'{name} failed with status {rc}. See {log}')
    return log.read_text()
if not a.graph and not a.inspect:
    run('openai-build',[sys.executable,'-IB',src/'rebuild.py','--out',graph,'--workers',a.workers],src)
if a.graph or not a.inspect:
    rec=graph/'records'
    g=read(rec/'graph.json')
    result=read(rec/'result.json')
    assert not result['pending'] and not result['failed'] and set(result['done'])==set(mods)
    assert g['dependencies']=={m:sorted({x for x in r['imports'] if x.startswith('OAI.')}) for m,r in mods.items()}
    assert '5045d0056413266e57c625dcd7c365b10e377c52' in g['version']
    assert {p.name for p in graph.iterdir()}=={'OAI','records'},'unexpected path in graph directory'
    for m,v in result['done'].items():
        p=rec/(m+'.json')
        assert v==sha(p),m
        r=read(p)
        assert r['module']==m and r['code']==0 and r['source']==mods[m]['sha256'] and r['log']==sha(rec/(m+'.log'))
        t=graph/m.replace('.','/')
        assert {t.name+k for k in ('.ir','.ir.sig','.olean','.olean.private','.olean.server')}==set(r['artifacts']),m
        for file,h in r['artifacts'].items():assert h==sha(t.parent/file),(m,file)
    assert len([p for p in (graph/'OAI').rglob('*') if p.is_file()])==4000
    print('Checked 800 modules and 4000 dependency artifacts')
if a.inspect:
    print('Inputs inspected. No proof was checked.')
    raise SystemExit(0)
app=dest/'application'
app.mkdir()
env['LEAN_PATH']=os.pathsep.join([str(app),str(graph),env['LEAN_PATH']])
names=['OEIS/Definition','OEIS/Reduction','OEIS/H1','OEIS/Domain','OEIS/Existence',
       'AE/Reduction','AE/Original','AE/JointFour','AE/FourExponentials','AE/H1',
       'AlaogluErdos','Threshold','RamanujanOEIS','Sequence','Prefix','Historical',
       'OEISAll','Intervals','Events']
diagnostics=['Reference','DeepReference','ThresholdTest','CheckRoot','CheckSuite','CheckEvents']
axioms={}
bound={}
for n in names+diagnostics:
    folder=src if n in names else checks
    out=app/(n+'.olean')
    out.parent.mkdir(parents=True,exist_ok=True)
    f=folder/(n+'.lean')
    s=run(n.replace('/','.'),[where,'-j1','-DautoImplicit=false','-o',out,n+'.lean'],folder,n.startswith('Check'))
    bound[n]={'source':sha(f),'object':sha(out)}
    assert 'sorryAx' not in s and 'declaration uses' not in s
    for label,ax in re.findall(r"'([^']+)' depends on axioms: \[([^\]]+)\]",s):
        assert set(a.strip() for a in ax.split(','))=={'propext','Classical.choice','Quot.sound'},(label,ax)
        axioms[label]=ax
assert len(axioms)==27 and 'OMA.S_oeis_a000705.main' in axioms and 'OMA.oeisH2' in axioms,len(axioms)
save(dest/'application.json',dict(bound=bound,axioms=axioms))
replay=dest/'kernel'
replay.mkdir()
s=run('native',[where,'-j2','--run','ReplaySuite.lean','Events','OMA.S_oeis_a000705.main','suite',replay],checks,True)
for needle in ('kernel_start empty=0 trust=0 ','kernel_success checked=','generated_extras=0 ',
        'literal_application_of_R1_to_H1_and_H2=true','audit_success target=OMA.S_oeis_a000705.main mode=suite'):
    assert needle in s,needle
n=int(re.search('kernel_success checked=([0-9]+)',s)[1])
assert n==int(re.search('kernel_start empty=0 trust=0 declarations=([0-9]+)',s)[1])
with (replay/'declarations.tsv').open() as f:assert sum(1 for _ in f)==n+1
save(dest/'pass.json',dict(end=now(),proof='OMA.S_oeis_a000705.main',mode='suite',declarations=n,
     source=sha(dest/'application.json'),inventory=sha(replay/'declarations.tsv'),log=sha(dest/'native.log')))
print('PASS full Lean suite from an empty kernel',n)
