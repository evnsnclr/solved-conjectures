"""Small external checker controls. No declaration from here enters a proof."""
from pathlib import Path
from hashlib import sha256
import json
import subprocess
import sys

binary,config,out=map(Path,sys.argv[1:])
out.mkdir()
settings=json.loads(config.read_text())
settings["pp_declars"]=["Identity"]
cfg=out/"config.json"
cfg.write_text(json.dumps(settings,indent=2)+"\n")

def binder(tag,idx,name,typ,body):
    return {"ie":idx,tag:{"binderInfo":"default","body":body,"name":name,"type":typ}}

# In de Bruijn notation, the first pair of binders represents
# ∀ p : Prop, p → p. The second pair gives fun p h => h.
rows=[{"meta":{"exporter":{"name":"lean4export","version":"3.1.0"},
       "format":{"version":"3.1.0"},"lean":{"githash":"819816b2e0a3bf405af45ae5c7af2491d8f5bee6","version":"4.33.1"}}},
      *[{"in":i,"str":{"pre":0,"str":s}} for i,s in enumerate(["p","h","Identity"],1)],
      {"ie":0,"sort":0},{"ie":1,"bvar":0},{"ie":2,"bvar":1},
      binder("forallE",3,2,1,2),binder("forallE",4,1,0,3),
      binder("lam",5,2,1,1),binder("lam",6,1,0,5)]
header={"name":3,"levelParams":[],"type":4}
cases={"valid":{"thm":dict(header,all=[3],value=6)},
       "wrong_type":{"thm":dict(header,all=[3],value=0)},
       "unapproved_axiom":{"axiom":dict(header,isUnsafe=False)}}
for label,decl in cases.items():
    data=b"".join(json.dumps(x,separators=(",",":")).encode()+b"\n" for x in rows+[decl])
    (out/(label+".ndjson")).write_bytes(data)
    p=subprocess.run([binary,cfg],input=data,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    (out/(label+".txt")).write_bytes(p.stdout)
    print(label,"input",sha256(data).hexdigest(),"exit",p.returncode)
    if label=="valid":
        if p.returncode!=0 or b"Checked 1 declarations with no errors" not in p.stdout:
            raise ValueError(p.stdout)
    elif p.returncode==0:
        raise ValueError("control should have been rejected")
print("accepted identity, rejected mismatched proof and non-allowlisted axiom")
