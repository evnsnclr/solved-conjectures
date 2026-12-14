from pathlib import Path
import hashlib, sys
src=Path(__file__).resolve().parent/'upstream'
base=Path(sys.argv[1])
base.mkdir(parents=True,exist_ok=False)
target=(src/'target.lean').read_text()
if not __debug__: raise ValueError("Run without -O")
def blob(data):
    return hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()
for file, check in [('Encoding','578884dcc6a66da20263eb880b4ee395b6166020'),
                    ('Real','c230e9669c43edbe427aee26fc34dbc255c38eca'),
                    ('Decidability','6b2d10ac29f174de30d09d90e85332fee81b3045')]:
    f=Path('FormalConjecturesForMathlib/ModelTheory')/(file+'.lean')
    data=(src/f).read_bytes()
    assert blob(data)==check, (file, blob(data))
    (base/f).parent.mkdir(parents=True, exist_ok=True)
    (base/f).write_bytes(data)
assert hashlib.sha256(target.encode()).hexdigest()=='cee8fb2a2eca8d675d78c2735529904ca56a29f6c8ae0bda374db71a0ae808a3'
def block(a,b):return target[target.index(a):target.index(b)]
(base/'Frozen.lean').write_text(target[:target.index('module\n')]+'''
import Mathlib
import FormalConjecturesForMathlib.ModelTheory.Real
import FormalConjecturesForMathlib.ModelTheory.Decidability

namespace TarskiExponentialFunctionProblem
open FirstOrder

'''+block('/-- The real version of Schanuel','/--\n**Macintyre').replace('@[category API, AMS 11]\n','')+'\nend TarskiExponentialFunctionProblem\n')
for file,check,module in [('R1','13604cf876e815157df7437fb027b7d7013a8f9a','Reduction'),('R1.H1','899ec4f0d1ae08c7dde34ca5c6f7ab42c29f0a5e','Parser'),('R1.H3','cb2944e38de2a4ecb0c2271e2836f1380e946283','Search')]:
 data=(src/(file+'.lean')).read_bytes()
 assert hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()==check
 s=data.decode().replace('\r\n','\n')
 if file=='R1':
  s='import Frozen\n'+s.split('\n',1)[1]
  old='type_of% @TarskiExponentialFunctionProblem.isDecidable_completeTheory_realExp_of_realSchanuelConjecture'
  assert s.count(old)==1
  s=s.replace(old,'RealSchanuelConjecture → (Language.orderedExpField.completeTheory ℝ).IsDecidable')
 else:
  s='import Reduction\n'+s.split('\n',1)[1]
  s=s.replace('theorem OMA.solution','theorem OMA.solution'+module)
 (base/(module+'.lean')).write_text(s)
