"""Optional offline Lean4Lean replay against the companion Lean and elementary results.
Pin the checker, compile from scratch and compare every name with the empty-kernel runs.
This script targets the native macOS toolchain described in LEAN4LEAN.md.
"""
import argparse,datetime as dt,hashlib,json,os,re,shutil,subprocess as sp,sys,tarfile
from pathlib import Path as P
if not __debug__:raise SystemExit('Use Python with assertions enabled')
os.umask(0o077)
base=P(__file__).resolve().parent
sys.path.insert(0,str(base))
import claims as c
ap=argparse.ArgumentParser(description=__doc__)
ap.add_argument('--out',type=P,required=True,help='fresh build directory outside this certificate')
ap.add_argument('--result',type=P,required=True,help='completed full-suite Lean package output')
ap.add_argument('--elementary',type=P,help='completed elementary package output')
args=ap.parse_args()
d=args.out.resolve()
result=args.result.resolve()
elementary=args.elementary.resolve() if args.elementary else None
assert all(not d.is_relative_to(p) for p in [base,result,elementary] if p)
def sha(p):
    with P(p).open('rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()
def read(p):return json.loads(P(p).read_bytes())
def now():return dt.datetime.now(dt.timezone.utc).isoformat()
def write(n,x):
    with (d/(n+'.json')).open('x') as f:json.dump(x,f,indent=2,sort_keys=True);f.write('\n')
def digest_files(root,files):return {k:sha(root/k) for k in files}
def check_result(r,module,size):
    done=read(r/'pass.json')
    assert done.get('root',done.get('proof'))==module and done['declarations']==size
    assert done['inventory']==sha(r/'kernel/declarations.tsv')
    return done
start=now()
plan=read(result/'plan.json')
receipt=check_result(result,c.root,134662)
assert receipt['mode']=='suite' and receipt['log']==sha(result/'native.log')
assert receipt['source']==sha(result/'application.json')
application=result/'application'
for name,info in read(result/'application.json')['bound'].items():
    assert info['object']==sha(application/(name+'.olean'))
graph=P(plan['graph'])
g=read(graph/'records/result.json')
assert not g['failed'] and not g['pending'] and len(g['done'])==800
for mod,h in g['done'].items():
    file=graph/'records'/(mod+'.json')
    assert sha(file)==h
    rec=read(file)
    assert rec['module']==mod and rec['code']==0 and len(rec['artifacts'])==5
    for f,x in rec['artifacts'].items():assert x==sha((graph/mod.replace('.','/')).parent/f)
ml=P(plan['mathlib'])
assert not d.is_relative_to(ml) and not d.is_relative_to(graph)
assert plan['mathlib_rev']=='d13f23b723b8a846827a245b89c10fc7d3f11612'
libs=plan['search'].split(os.pathsep)
assert len(libs)==9 and sha(P(libs[0])/'Mathlib.olean')==plan['mathlib_object']
ob='OEIS705.Obstruction.exact_obstruction'
if elementary:
    other=check_result(elementary,ob,18621)
    obplan=read(elementary/'plan.json')
    assert obplan['version']==plan['toolchain']
    assert obplan['mathlib']==plan['mathlib_object']
    assert sorted(obplan['path'].split(os.pathsep))==sorted([str(elementary/'objects'),*libs])
    for n,h in other['objects'].items():assert h==sha(elementary/'objects'/(n+'.olean'))
d.mkdir(parents=True)
tool=P(sp.check_output(['lean','--print-prefix'],cwd=base,text=True).strip()).resolve()
lean=tool/'bin/lean'
clang=P('/usr/bin/clang')
assert clang.is_file()
version=sp.check_output([lean,'--version'],text=True).strip()
assert version==plan['toolchain'] and '5045d0056413266e57c625dcd7c365b10e377c52' in version
pin='0048ed71e784ecb5344de3c056cc415e8564f016'
inputs=digest_files(base,['Recheck.lean','UseAll.lean','claims.py','lean4lean.tar.gz','lean4lean_replay.py'])
assert inputs['lean4lean.tar.gz']=='604b836fcfaaef7f98c3439e5c55982c98f16c49004ea2d11fe11d7278bb8ad7'
assert inputs['Recheck.lean']=='a644a2e89e9ec87e964203096f051f9b2b6c5686fe522f6e0990abc172cacddb'
write('plan',dict(start=start,argv=sys.argv,base=str(base),inputs=inputs,lean=str(lean),version=version,
    compiler=str(clang),result=str(result),suite=sha(result/'pass.json'),elementary=str(elementary) if elementary else None,
    small=sha(elementary/'pass.json') if elementary else None,checker=pin))
kernel=d/'lean4lean'
with tarfile.open(base/'lean4lean.tar.gz') as tf:
    assert tf.pax_headers['comment']==pin
    for m in tf:
        top,*parts=P(m.name).parts
        assert top=='lean4lean-'+pin and (m.isdir() or m.isfile()) and '..' not in parts
        if m.isfile():
            assert m.mode & 0o111==0
            p=kernel.joinpath(*parts)
            assert p.resolve().is_relative_to(kernel) and not p.exists()
            p.parent.mkdir(parents=True,exist_ok=True)
            with p.open('xb') as h:h.write(tf.extractfile(m).read())
def git_id(kind,content):
    return hashlib.sha1(kind+b' '+str(len(content)).encode()+bytes(1)+content).digest()
def tree(path):
    data=bytearray()
    for p in sorted(path.iterdir(),key=lambda v:v.name.encode()+(b'/' if v.is_dir() else b'')):
        data.extend((b'40000 ' if p.is_dir() else b'100644 ')+p.name.encode()+bytes(1))
        data.extend(tree(p) if p.is_dir() else git_id(b'blob',p.read_bytes()))
    return git_id(b'tree',bytes(data))
assert tree(kernel).hex()=='e728511605ce557bc21f457ef8bcaaa530e82260'
def battrev(p):return next(r['rev'] for r in read(p/'lake-manifest.json')['packages'] if r['name']=='batteries')
batteries=ml/'.lake/packages/batteries'
assert battrev(ml)==battrev(kernel)=='f2effa3d803fda822b1f97b806c47cf2adfbcbc2'
build=d/'build'
build.mkdir()
env=dict(os.environ,LEAN_PATH=str(build),LEAN_SRC_PATH=os.pathsep.join(map(str,[base,kernel,batteries])),
         LEAN_SYSROOT=str(tool),LEAN_NUM_THREADS='2',CLANG_MODULE_CACHE_PATH=str(d/'clang'))
steps=[]
def run(n,cmd,cwd=d):
    cmd=list(map(str,cmd))
    out=d/(n+'.log')
    rec=dict(args=cmd,cwd=str(cwd),path=env['LEAN_PATH'],start=now())
    write(n+'.start',rec)
    print(rec['start'],n,flush=True)
    with out.open('xb') as h:
        p=sp.Popen(cmd,stdout=h,stderr=h,cwd=cwd,env=env)
        rec.update(pid=p.pid,rc=p.wait(),end=now())
    rec['log']=sha(out)
    write(n+'.end',rec)
    if rec['rc']!=0:
        print(out.read_text()[-5000:])
        raise SystemExit(n+' failed')
    steps.append(n)
    return out.read_text()
sources={}
objs=[]
def build_one(mod):
    if mod in sources:return
    if mod=='Recheck':wd=base
    elif mod.startswith('Batteries.'):wd=batteries
    elif mod.startswith('Lean4Lean.'):wd=kernel
    else:return
    src=P(*mod.split('.')).with_suffix('.lean')
    sources[mod]=sha(wd/src)
    for name in re.findall(r'^(?:(?:public|meta|private|all) +)*import +(?:all +)?([A-Za-z0-9_.]+)',(wd/src).read_text(),re.M):
        build_one(name)
    target=(build/src).with_suffix('.olean')
    target.parent.mkdir(parents=True,exist_ok=True)
    code=target.with_suffix('.c')
    obj=target.with_suffix('.o')
    run('lean-'+mod,[lean,'-j1','-o',target,'-c',code,src],wd)
    run('cc-'+mod,[clang,'-O2','-I',tool/'include','-c',code,'-o',obj])
    objs.append(obj)
build_one('Recheck')
lib=tool/'lib/lean'
exe=d/'recheck'
run('link',[clang,'-o',exe,*objs,'-L',lib,'-Wl,-rpath,'+str(lib),'-lleanshared','-lleanshared_1','-lleanshared_2','-lInit_shared'])
def setpath(files):env['LEAN_PATH']=os.pathsep.join(map(str,[*files,*libs]))
setpath([application,graph])
join=run('join',[lean,'-j1','-DautoImplicit=false','-o',d/'UseAll.olean','UseAll.lean'],base)
assert "'ExtraReplay.allTargets' depends on axioms: [propext, Classical.choice, Quot.sound]" in join and 'sorryAx' not in join
def replay(tag,r,mod,root,required,extra):
    inventory=d/(tag+'.txt')
    # On macOS the shell can raise the stack soft limit even when Python cannot.
    # Use a literal command and pass every path and theorem as positional data.
    stack='ulimit -s "$(ulimit -Hs)" && exec "$@"'
    log=run(tag,['/bin/bash','-ec',stack,'recheck',exe,inventory,mod,root,*required])
    assert all('required theorem found '+n+'\n' in log for n in required)
    assert re.search(r'^PASS [1-9][0-9]* kernel additions by Lean4Lean with identical target type and body$',log,re.M)
    names=inventory.read_text().splitlines()
    with (r/'kernel/declarations.tsv').open() as f:
        next(f)
        native=[row.split('\t')[2] for row in f]
    assert len(names)==len(set(names)) and len(native)==len(set(native))
    assert set(names)==set(native)|set(extra) and not set(native)&set(extra)
    assert f'inventory {len(names)} entries with matching types and values' in log
    print('PASS',tag,len(names),'entries',len(extra),'extra',flush=True)
    return dict(size=len(names),inventory=sha(inventory),native=sha(r/'kernel/declarations.tsv'),extra=extra,log=sha(d/(tag+'.log')))
out={}
if elementary:
    setpath([elementary/'objects'])
    out['elementary']=replay('elementary',elementary,'Converse',ob,['OEIS705.Obstruction.necessary','OEIS705.Obstruction.chain',
        'OEIS705.has_maximum','OEIS705.member_iff','OMA.oeisH1',c.ns+'.main'],[])
setpath([d,application,graph])
out['suite']=replay('suite',result,'UseAll','ExtraReplay.allTargets',c.required,['ExtraReplay.allTargets'])
write('pass',dict(start=start,end=now(),kernel=sha(exe),objects=digest_files(d,['UseAll.olean']),sources=sources,steps=steps,runs=out))
print('PASS Lean4Lean from bundled source',flush=True)
