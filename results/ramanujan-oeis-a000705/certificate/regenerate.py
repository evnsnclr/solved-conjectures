"""Optional offline provenance test. Build lean4export from bundled sources.
Regenerate an export from Lean and compare its decompressed bytes to the
certificate. This does not replace the separate kernel checks in verify.py.
"""
import argparse,datetime as dt,hashlib,importlib.util,json,os,shutil,subprocess as sp,sys,tarfile
from pathlib import Path as P
if not __debug__:raise SystemExit('Use Python with assertions enabled')
os.umask(0o077)
base=P(__file__).resolve().parent
spec=importlib.util.spec_from_file_location('claims',base/'claims.py')
c=importlib.util.module_from_spec(spec)
spec.loader.exec_module(c)
def sha(f):
    with P(f).open('rb') as h:return hashlib.file_digest(h,'sha256').hexdigest()
def read(p):return json.loads(P(p).read_bytes())
def now():return dt.datetime.now(dt.timezone.utc).isoformat()
def log(p,d):
    with p.open('x') as h:json.dump(d,h,indent=2,sort_keys=True);h.write('\n')
def tool(n):
    f=shutil.which(n)
    if not f:raise RuntimeError('Tool required: '+n)
    return f
def digest(f):
    z=sp.Popen([tool('zstd'),'-qdc',f],stdout=sp.PIPE)
    with z.stdout as h:
        a=hashlib.sha256()
        while x:=h.read(1048576):a.update(x)
    assert z.wait()==0
    return a.hexdigest()
ap=argparse.ArgumentParser(description=__doc__)
ap.add_argument('--mode',required=True,choices=['reference','proof','direct'])
ap.add_argument('--out',type=P,required=True,help='fresh output directory')
ap.add_argument('--mathlib',type=P,help='pinned Mathlib build, required in reference mode')
ap.add_argument('--result',type=P,help='completed companion reproduce.py output, for proof or direct mode')
args=ap.parse_args()
d=args.out.resolve()
d.mkdir(parents=True)
mode=args.mode
start=now()
lean=tool('lean')
ver=sp.check_output([lean,'--version'],cwd=base,text=True).strip()
assert '4.34.1' in ver and '5045d0056413266e57c625dcd7c365b10e377c52' in ver
prefix=P(sp.check_output([lean,'--print-prefix'],cwd=base,text=True).strip()).resolve()
lean=str(prefix/'bin/lean')
assert sp.check_output([lean,'--version'],text=True).strip()==ver
env=dict(os.environ,LEAN_NUM_THREADS='2',LEAN_SYSROOT=str(prefix),CLANG_MODULE_CACHE_PATH=str(d/'clang'))
app=[]
if mode=='reference':
    assert args.mathlib and not args.result
    ml=args.mathlib.resolve()
else:
    assert args.result and not args.mathlib
    result=args.result.resolve()
    plan=read(result/'plan.json')
    receipt=read(result/'pass.json')
    assert receipt['mode']=='suite' and receipt['proof']==c.root and receipt['declarations']>0
    assert receipt['inventory']==sha(result/'kernel/declarations.tsv')
    assert receipt['log']==sha(result/'native.log') and receipt['source']==sha(result/'application.json')
    assert plan['toolchain']==ver and plan['mathlib_rev']=='d13f23b723b8a846827a245b89c10fc7d3f11612'
    ml=P(plan['mathlib'])
    compiled=result/'application'
    entries=read(result/'application.json')['bound']
    assert len(entries)==25 and 'Events' in entries and 'RamanujanOEIS' in entries
    for name,record in entries.items():assert record['object']==sha(compiled/(name+'.olean'))
    graph=P(plan['graph'])
    graph_result=read(graph/'records/result.json')
    assert not graph_result['failed'] and not graph_result['pending'] and len(graph_result['done'])==800
    for name,h in graph_result['done'].items():
        file=graph/'records'/(name+'.json')
        assert sha(file)==h
        r=read(file)
        assert r['module']==name and r['code']==0 and len(r['artifacts'])==5
        for obj,v in r['artifacts'].items():assert v==sha((graph/name.replace('.','/')).parent/obj)
    app=[compiled,graph]
def lib(p):return p/'.lake/build/lib/lean'
pkgs=sorted(x['name'] for x in read(ml/'lake-manifest.json')['packages'])
libs=[lib(ml)]+[lib(ml/'.lake/packages'/p) for p in pkgs]
assert len(pkgs)==8 and (ml/'lean-toolchain').read_text().strip()=='leanprover/lean4:v4.34.1'
mlhash=sha(libs[0]/'Mathlib.olean')
if mode!='reference':assert mlhash==plan['mathlib_object']
env['LEAN_SRC_PATH']=str(ml)
archive=base/(mode+'.ndjson.zst')
inputs={f.name:sha(f) for f in base.iterdir() if f.is_file() and (f.suffix in ('.lean','.py') or f.name=='lean4export.tar.gz' or f==archive)}
if mode!='direct':assert archive.name in inputs
log(d/'plan.json',dict(start=start,mode=mode,inputs=inputs,cmd=sys.argv,working_directory=str(base),
   version=ver,lean=lean,mathlib=str(ml),mathlib_hash=mlhash,app=list(map(str,app)),libs=list(map(str,libs))))
def run(n,cmd,cwd=base):
    cmd=list(map(str,cmd))
    rec=dict(cmd=cmd,cwd=str(cwd),path=env['LEAN_PATH'],start=now())
    log(d/(n+'.start.json'),rec)
    print(rec['start'],n,cmd,flush=True)
    out=d/(n+'.log')
    with out.open('xb') as f:
        p=sp.Popen(cmd,cwd=cwd,env=env,stdout=f,stderr=sp.STDOUT)
        rec.update(pid=p.pid,status=p.wait(),finished=now())
    rec['log']=sha(out)
    log(d/(n+'.end.json'),rec)
    if rec['status']!=0:
        print(out.read_text()[-4500:],flush=True)
        raise RuntimeError(n+' failed')
def path(seq):env['LEAN_PATH']=os.pathsep.join(map(str,seq))
def build(n):
    run(n,[lean,'-j1','-DautoImplicit=false','-o',d/(n+'.olean'),n+'.lean'])
    assert 'sorryAx' not in (d/(n+'.log')).read_text() and (d/(n+'.olean')).is_file()
if mode=='direct':
    path([d,*libs]);build('SuiteReference')
    path([d,*app,*libs]);build('CheckEvery')
    path([*app,*libs]);build('UseAll')
    assert "'ExtraReplay.allTargets' depends on axioms:" in (d/'UseAll.log').read_text()
    assert all(sha(base/n)==h for n,h in inputs.items())
    log(d/'pass.json',dict(end=now(),mode=mode,objects={n:sha(d/(n+'.olean')) for n in ['SuiteReference','CheckEvery','UseAll']}))
    print('PASS direct Lean comparisons with original reference and full conjunction')
    sys.exit(0)
export=d/'export'
export.mkdir()
driver=base/'lean4export.tar.gz'
assert sha(driver)=='6841a09bbb920432388c6f260e3c43db3b9f73589b20658e0341c3b65104eb29'
top='lean4export-076e8e57707e813375e8f9da8bf989799ace9680'
with tarfile.open(driver,'r:gz') as tf:
    for name in ['Export.lean','Main.lean']:
        m=tf.getmember(top+'/'+name)
        assert m.isreg()
        (export/name).write_bytes(tf.extractfile(m).read())
path([export])
cc=tool(os.environ.get('CC') or ('/usr/bin/clang' if sys.platform=='darwin' else 'cc'))
for n in ('Export','Main'):
    run('lean-'+n,[lean,'-j1','-o',n+'.olean','-c',n+'.c',n+'.lean'],export)
    run('cc-'+n,[cc,'-O2','-I'+str(prefix/'include'),'-c',n+'.c','-o',n+'.o'],export)
libdir=str(prefix/'lib/lean')
exe=export/'lean4export'
link=[cc,'-o',exe,'Export.o','Main.o','-L'+libdir,'-Wl,-rpath,'+libdir]
if sys.platform=='darwin':link+=['-Wl,-stack_size,0x10000000']
run('link',link+['-lleanshared','-lleanshared_1','-lleanshared_2','-lInit_shared'],export)
if mode=='reference':
    path([d,*libs])
    for name in ['Exact','DeepReference','Entry','Extended','Every','Aligned']:build(name)
    module='Aligned';names=c.types
else:
    path([*app,*libs])
    module='Events';names=c.targets
out=d/archive.name
call=[str(exe),module,'--',*names]
zipcmd=[tool('zstd'),'-T1','-3','-q','-o',str(out)]
rec=dict(start=now(),export=call,compress=zipcmd,exporter=sha(exe),path=env['LEAN_PATH'])
log(d/'export.start.json',rec)
print('Export',module,len(names),'targets',flush=True)
with (d/'export.log').open('xb') as err:
    x=sp.Popen(call,cwd=base,env=env,stdout=sp.PIPE,stderr=err)
    z=sp.Popen(zipcmd,cwd=base,env=env,stdin=x.stdout,stderr=err)
    x.stdout.close()
    rec.update(export_pid=x.pid,zip_pid=z.pid,zip_status=z.wait(),export_status=x.wait(),end=now())
log(d/'export.end.json',rec)
assert rec['zip_status']==rec['export_status']==0
check=dict(mode=mode,packed=sha(out),original=sha(archive),raw=digest(out),original_raw=digest(archive))
log(d/'digests.json',check)
assert check['raw']==check['original_raw'],check
assert all(sha(base/n)==h for n,h in inputs.items())
log(d/'pass.json',dict(end=now(),**check))
print('PASS regenerated',mode,'uncompressed SHA-256 matches',check['raw'],'same compressed bytes',check['packed']==check['original'])
