"""Offline interpretation checks and the positive rational case only. No deep dependency is available on the search path."""
import argparse,datetime,hashlib,json,os,re,shutil,subprocess as sp,sys,tarfile
from pathlib import Path as P
if not __debug__ or sys.version_info<(3,11):raise SystemExit('Use Python 3.11+ with assertions enabled.')
os.umask(0o077)
base=P(__file__).resolve().parent
stem='ramanujan-oeis-a000705-elementary'
ap=argparse.ArgumentParser(description=__doc__)
ap.add_argument('--archive',type=P,default=base.parent/(stem+'.tar.gz'))
ap.add_argument('--out',type=P,required=True,help='fresh build directory outside the inputs')
ap.add_argument('--mathlib',type=P,required=True,help='prebuilt local Mathlib at the pinned revision')
a=ap.parse_args()
ml=a.mathlib.resolve()
out=a.out.resolve()
arc=a.archive.resolve()
src=out/'sources'
obj=out/'objects'
kernel=out/'kernel'
def now():return datetime.datetime.now(datetime.timezone.utc).isoformat()
def sha(p):
    with P(p).open('rb') as h:return hashlib.file_digest(h,'sha256').hexdigest()
def save(n,d):
    with (out/(n+'.json')).open('x') as f:json.dump(d,f,indent=2,sort_keys=True)
def verify(n,x,y):
    assert x==y,n
    print('MATCH',n,hashlib.sha256(x.encode()).hexdigest(),flush=True)
def body(s,k,end='\n\n'):
    assert s.count(k)==1,k
    v=s.split(k)[1]
    assert end in v,k
    return v.split(end)[0].strip()
start=now()
pins={'Extensional.lean':'ac18cab196671adc7addca370bc363030d7ebc038a30c642e21ed29cf04b072f',
      'ReplayArithmetic.lean':'efbc3f4d15e2dd77f98b9ecf6cc6583dbffa5b4a410beb89e4ec49685054ac08',
      'question.lean.txt':'2aeb7f3663d9ae936288fdbf04c0251a0e61210053d3b2344e61d4fc18b9a23b'}
assert all(sha(base/f)==h for f,h in pins.items())
assert sha(arc)=='07a4da3d043cd72b75e8624a0f025b17b82ee75802a45d33d3bca1cf4055e083'
assert not out.is_relative_to(ml) and not out.is_relative_to(base)
out.mkdir(parents=True)
for d in (src/'OEIS',obj/'OEIS',kernel):d.mkdir(parents=True)
mods=['OEIS/Definition','OEIS/Domain','OEIS/Reduction']
with tarfile.open(arc,'r:gz') as tar:
    def file(n):
        m=tar.getmember(stem+'/'+n)
        assert m.isreg()
        return tar.extractfile(m).read()
    reference=file('SuiteReference.lean').decode()
    for n in [s+'.lean' for s in mods]+['lean-toolchain','lake-manifest.json']:
        (src/n).write_bytes(file(n))
for f in ['Extensional.lean','ReplayArithmetic.lean']:(src/f).write_bytes((base/f).read_bytes())
pin=(base/'question.lean.txt').read_text()
e=(src/'Extensional.lean').read_text()
assert re.findall('^import (.+)$',e,re.M)==[n.replace('/','.') for n in mods]
key='def IsSHC (n : ℕ) : Prop :='
verify('IsSHC',body(pin,key),body((src/'OEIS/Definition.lean').read_text(),key))
verify('Pinned',body(pin,'theorem main :',' := by'),body(e,'def Pinned : Prop :='))
key='def Member (n : ℕ) : Prop :='
verify('Member',body(reference,key),body((src/'OEIS/Domain.lean').read_text(),key))
verify('Entry',body(reference,'def literal : Prop :='),body(e,'def Entry : Prop :='))
def requirements(d):return {p['name']:p['rev'] for p in json.loads((d/'lake-manifest.json').read_bytes())['packages']}
deps=requirements(src)
assert deps.pop('mathlib')=='d13f23b723b8a846827a245b89c10fc7d3f11612'
assert deps==requirements(ml)
assert (ml/'lean-toolchain').read_text().strip()==(src/'lean-toolchain').read_text().strip()=='leanprover/lean4:v4.34.1'
lean=shutil.which('lean')
assert lean
version=sp.check_output([lean,'--version'],cwd=src,text=True).strip()
assert '4.34.1' in version and '5045d0056413266e57c625dcd7c365b10e377c52' in version
libs=[p/'.lake/build/lib/lean' for p in [ml,*[ml/'.lake/packages'/k for k in sorted(deps)]]]
env=dict(os.environ,LEAN_NUM_THREADS='2',LEAN_SRC_PATH=str(ml),LEAN_PATH=os.pathsep.join(map(str,[obj,*libs])))
save('plan',dict(start=start,argv=sys.argv,path=env['LEAN_PATH'],lean=lean,version=version,script=sha(__file__),
    inputs=pins,archive=sha(arc),mathlib=sha(libs[0]/'Mathlib.olean'),proof_inputs={n:sha(src/(n+'.lean')) for n in mods}))
def run(n,*args):
    label=n.replace('/','.')
    cmd=[lean,*map(str,args)]
    print(now(),'running',label,flush=True)
    before=dict(start=now(),cwd=str(src),args=cmd,path=env['LEAN_PATH'])
    save(label+'.start',before)
    f=out/(label+'.log')
    with f.open('xb') as h:
        proc=sp.Popen(cmd,cwd=src,stdout=h,stderr=h,env=env)
        rc=proc.wait()
    save(label+'.end',dict(**before,pid=proc.pid,rc=rc,end=now(),log=sha(f)))
    text=f.read_text()
    if rc:
        print(text[-4000:])
        raise SystemExit(rc)
    assert 'sorryAx' not in text and 'declaration uses' not in text
    return text
data={}
for n in [*mods,'Extensional']:
    target=obj/(n+'.olean')
    report=run(n,'-j1','-DautoImplicit=false','-o',target,n+'.lean')
    data[n]=sha(target)
names=['OEIS705.Extensional.'+s for s in ['r1_type','pinned','entry','tie_iff','keep_ties','rational','edge','bundle']]
for n in names:assert "'"+n+"' depends on axioms: [propext, Classical.choice, Quot.sound]" in report
root=names[-1]
log=run('replay','-j2','--run','ReplayArithmetic.lean','Extensional',root,'arithmetic',kernel)
for mark in ['oai_decls=0','isolated_without_solved_roots_or_deep_proof=true','kernel_start empty=0 trust=0 declarations=17599',
        'kernel_success checked=17599 generated_extras=0','audit_success target='+root+' mode=arithmetic']:
    assert mark in log,mark
with (kernel/'declarations.tsv').open() as f:
    next(f);rows=[line.rstrip().split('\t') for line in f]
closure={r[2] for r in rows}
assert set(names)<=closure and len(closure)==len(rows)==17599
assert all(r[-2:]==['false','false'] for r in rows)
assert not closure&{'OMA.oeisH1','OMA.oeisH2','OMA.S_oeis_a000705.main','OEIS705.member_iff','sorryAx'}
assert 'OMA.R_oeis_a000705_R1.no_rational_threshold_collision' in closure
save('pass',dict(end=now(),verdict='PASS',root=root,objects=data,names=names,count=len(closure),inventory=sha(kernel/'declarations.tsv')))
print('PASS arithmetic specifications, all ties and all strictly positive rational exponents, 17599 declarations.')
