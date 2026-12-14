"""Check a full 4.33.1 Tarski proof export with Nanoda.

Usage: python3 -IB tarski/native/replay.py PROOF.ndjson.zst NANODA NEW_OUTPUT
Requires Python 3.11+ and zstd. The archive may be recompressed.
"""
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
from datetime import datetime, timezone
from uuid import uuid4

here=Path(__file__).resolve().parent
proof,checker,out=[Path(p).resolve() for p in sys.argv[1:]]
config=here/"nanoda.json"
wrapper=here/"archive.py"
expected="88cec761e1e4c96f4685390318a261a48131ff28ced4ed1667fbb87e351181dc"
transcript="e660026d52a06a52e36e80002e48b4175ea23d356dc34ddf97866075672689b7"
config_digest="659ad03e75fb168b6761b46ad431809f61d1ea1d53a248316317e9878244aa74"

def sha(p):
    with p.open("rb") as s:
        return hashlib.file_digest(s,"sha256").hexdigest()
def save(name,fields):
    with (out/(name+".json")).open("x") as f:
        json.dump(dict(id=uid,utc=datetime.now(timezone.utc).isoformat(),**fields),f,indent=2)
        f.write("\n")

if sha(config)!=config_digest:
    raise ValueError("wrong checker configuration")
uid=str(uuid4())
out.mkdir()
cmd=[sys.executable,"-IB",str(wrapper),"verify",str(proof),str(checker),str(config)]
result=out/"printed.txt"
jobs=subprocess.check_output(["ps","-axo","pid,ppid,comm"],text=True)
save("plan",dict(purpose="Independent check of native unrestricted Tarski root",
     command=cmd,cwd=str(out),inputs={str(p):sha(p) for p in
     (Path(__file__).resolve(),wrapper,config,checker,proof)},output=str(result),
     expected=expected,free=shutil.disk_usage(out).free,load=os.getloadavg(),
     related=[s for s in jobs.splitlines() if s.endswith(("lean","nanoda_bin","kernel-check"))]))
with result.open("xb") as f:
    proc=subprocess.Popen(cmd,cwd=out,stdin=subprocess.DEVNULL,stdout=f,stderr=subprocess.STDOUT)
    save("start",dict(pid=proc.pid))
    rc=proc.wait()
text=result.read_text(errors="replace")
h=sha(result)
passed=(rc==0 and h==transcript and
        "theorem TarskiExponentialFunctionProblem.tarski_exponential_function_problem :" in text and
        text.endswith("Checked 244915 declarations with no errors\n"
                      f"uncompressed bytes 2627225434 sha256 {expected}\n"))
save("done",dict(pid=proc.pid,exit=rc,transcript=h,match=passed))
if not passed:
    raise SystemExit(f"Failed checker, proof digest or transcript verification. See {result}")
print("Checked 244915 declarations with no errors")
print("Native proof SHA-256",expected)
