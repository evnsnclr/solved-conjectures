import os,re,sys,json,hashlib,subprocess,shlex,shutil
from pathlib import Path
src=Path('build/cleanSources').resolve()
out=Path('build/cleanML').resolve()
run=Path(os.environ['RUN'])
lean=Path(os.environ['LEAN']).resolve()
assert '5045d0056413266e57c625dcd7c365b10e377c52' in subprocess.check_output([lean,'--version'],text=True)
out.mkdir(exist_ok=True)
lib=out/'lib'
lib.mkdir(exist_ok=True)
env=dict(os.environ,HOME=str(out),TMPDIR=str(out),LEAN_PATH=str(lib),LEAN_NUM_THREADS='1',LEAN_SYSROOT=str(lean.parent.parent))
roots={'Mathlib':'mathlib','Batteries':'batteries','ProofWidgets':'proofwidgets','Aesop':'aesop','Qq':'Qq','Plausible':'plausible','LeanSearchClient':'LeanSearchClient','ImportGraph':'importGraph','Cli':'Cli'}
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def obj(n):return 'lib/'+n.replace('.','/')+'.olean'
seen={}
lines=['rule lean','  command = '+shlex.quote(str(lean))+' -j1 $flags -R "$base" -o "$out" "$file"','  description = $out']
imports=re.compile(r'^\s*(?:(?:public|private|meta|all)\s+)*import\s+(?:all\s+)?([\w.]+)',re.M)
def add(n):
 if n in seen:return
 base=src/roots[n.split('.')[0]]
 file=base/(n.replace('.','/')+'.lean')
 t=file.read_text().split('/-!',1)[0]
 seen[n]=sha(file)
 t=re.sub(r'(?s)/-.*?-/', '',t)
 ds=sorted({m for m in imports.findall(t) if m.split('.')[0] in roots and m!=n and (src/roots[m.split('.')[0]]/(m.replace('.','/')+'.lean')).exists()})
 for m in ds:add(m)
 (out/obj(n)).parent.mkdir(exist_ok=True,parents=True)
 flags='-DautoImplicit=false -DmaxSynthPendingDepth=3 -Dpp.unicode.fun=true -Dweak.linter.unreachableTactic=false' if n.startswith('Mathlib') else ''
 lines.extend(['build '+obj(n)+': lean '+str(file)+' | '+' '.join(map(obj,ds)),'  flags = '+flags,'  file = '+str(file),'  base = '+str(base)])
add('Mathlib')
plan=run/'build.ninja'
plan.write_text('\n'.join(lines)+'\n')
(run/'sources.json').write_text(json.dumps(seen,sort_keys=True,indent=2))
cmd=['ninja','-f',str(plan),'-j',sys.argv[1],'-k','2',obj('Mathlib')]
print(len(seen),cmd,flush=True)
assert shutil.disk_usage(out).free>3*1024**3
subprocess.run(cmd,cwd=out,env=env,check=True)
objs={str(p.relative_to(lib)):sha(p) for p in sorted(lib.rglob('*')) if p.is_file()}
assert all(obj(n)[4:] in objs for n in seen)
(run/'objects.json').write_text(json.dumps(objs,sort_keys=True,indent=2))
print('compiled',len(seen),len(objs))
