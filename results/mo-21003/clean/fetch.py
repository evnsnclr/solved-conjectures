from pathlib import Path
import os,subprocess,hashlib,json,tarfile
D=Path(os.environ['RUN'])
def get(name,url,rev):
 p=D/name
 a=p.with_suffix('.tgz')
 src='https://codeload.github.com/'+url.split('github.com/')[1]+'/tar.gz/'+rev
 subprocess.run(['curl','-fsSL','--retry','3','-o',str(a),src],check=True)
 print(name,src,hashlib.sha256(a.read_bytes()).hexdigest(),flush=True)
 with tarfile.open(a) as t:
  for f in t:
   if f.isfile():
    target=p/Path(*Path(f.name).parts[1:])
    assert target.resolve().is_relative_to(p)
    target.parent.mkdir(parents=True,exist_ok=True)
    target.write_bytes(t.extractfile(f).read())
get('mathlib','https://github.com/leanprover-community/mathlib4','d13f23b723b8a846827a245b89c10fc7d3f11612')
m=(D/'mathlib/lake-manifest.json').read_bytes()
assert hashlib.sha256(m).hexdigest()=='8f67b2cf24143ac091cdb425e886c2164b2fc2d6fbccd6db9454b697f9541a67'
for p in json.loads(m)['packages']:get(p['name'],p['url'],p['rev'])
