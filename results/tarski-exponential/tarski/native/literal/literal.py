"""Build OMA.solution against the literal upstream file, in a fresh module tree.

First run original.py build and compare, and replay33.py --solution.
Only the four operation-level base objects are shared with the latter.
Each later proof module is elaborated again, with the actual upstream import.
"""
from pathlib import Path
from argparse import ArgumentParser
import fcntl
import hashlib
import json
import os
import re
import runpy
import subprocess
import sys
import uuid
from types import SimpleNamespace

here = Path(__file__).resolve().parent
repo = here.parents[2]
o = SimpleNamespace(**runpy.run_path(str(here / "original.py")))
parser = ArgumentParser(description=__doc__)
parser.add_argument("output", type=Path)
parser.add_argument("--upstream", type=Path, required=True)
parser.add_argument("--native", type=Path, required=True)
parser.add_argument("--nanoda", action="store_true")
args = parser.parse_args()
out = args.output.resolve()
up = args.upstream.resolve()
base = args.native.resolve()
lean = Path(os.environ["LEAN33"]).resolve()
fc = Path(os.environ["FC"]).resolve()
target = "TarskiExponentialFunctionProblem.tarski_exponential_function_problem"
if Path.cwd().resolve() != repo:
    raise SystemExit("run from the repository root")
if not any((repo / d).resolve() in out.parents for d in ("build",)):
    raise SystemExit("local build directories only")
out.mkdir(parents=True,exist_ok=True)
lock=(out/"driver.lock").open("a")
fcntl.flock(lock,fcntl.LOCK_EX|fcntl.LOCK_NB)
src = out / "src"
lib = out / "lib"
for d in (lib,src,out/"tmp",out/"audit"):
    d.mkdir(exist_ok=True)

def sha(path):
    with Path(path).open("rb") as f:
        return hashlib.file_digest(f,"sha256").hexdigest()

def put(p,data):
    if not p.exists():
        with p.open("xb") as f:
            f.write(data)
    o.require(p.read_bytes()==data, "changed input "+str(p))

def original():
    # Bind the pins and all source and object digests to a successful
    # original.py comparison, independently of the new proof build.
    pins=o.read(up/"pins.json")
    o.require(pins["root"]==o.ROOT and pins["commit"]==o.PIN and
              pins["compiler_sha256"]==sha(lean) and
              "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in pins["toolchain"], "upstream version")
    o.require(pins["source_sha256"][o.file_name(o.ROOT)]==o.TARGET, "original source digest")
    compared=[]
    for directory in sorted((up/"jobs").iterdir()):
        doc=o.read(directory/"done.json")
        if doc["stage"]=="compare" and doc["exit"]==0:
            compared.append(doc)
    o.require(bool(compared), "no successful original comparison")
    records=compared[-1]["results"]
    for file,h in pins["source_sha256"].items():
        o.require(sha(up/"src"/file)==h,"changed original source "+file)
    for name in pins["order"]:
        obj=up/"lib/lean"/Path(o.file_name(name)).with_suffix(".olean")
        o.require(obj.exists() and o.outputs(obj)==records[name]["hashes"],"changed object "+name)
    libraries=[]
    for p in json.loads((repo/"tarski/upstream/fc-manifest.json").read_text())["packages"]:
        d=fc/".lake/packages"/p["name"]
        rev=o.git(d,"rev-parse","HEAD").decode().strip()
        o.require(rev==p["rev"]==pins["dependencies"][p["name"]], "changed dependency "+str(d))
        libraries.append(d/".lake/build/lib/lean")
    return libraries,records[o.ROOT]["hashes"],compared[-1]["id"]

def inputs():
    steps=[json.loads(l) for l in (base/"run.jsonl").read_text().splitlines()]
    o.require(len({r["id"] for r in steps})==1,"inconsistent base build")
    staged=next(r["sources"] for r in steps if r["phase"]=="prepared")
    for name in ["RawStatement","CrossRaw","RawSignature","NativeSchanuel"]:
        plan,start,end=[next(r for r in steps if r.get("step")==name and r["phase"]==k)
                        for k in ("plan","start","end")]
        obj=base/"src"/(name+".olean")
        o.require(Path(plan["output"])==obj and start["pid"]==end["pid"] and end["exit"]==0 and
                  sha(obj)==end["result"] and sha(plan["log"])==end["log"],"invalid base object "+name)
        if name=="NativeSchanuel":
            o.require(plan["inputs"][str(base/"combined.pack")]==
                      "c3cc1c59a51fd09a1cb1a335bef0521b93679d6aff66a9423225f77aad1cbb83","wrong pack")
        else:
            o.require(sha(here.parent/"lean"/(name+".lean"))==staged[name],"raw source changed")
        dest=lib/obj.name
        if not dest.is_symlink():
            dest.symlink_to(obj)
        o.require(dest.resolve()==obj,"unexpected symlink")
        built[name]={str(dest):end["result"]}
    # Leave the local Frozen definition, local target and three FC
    # module copies out of this tree. The originals come from up/lib/lean.
    for name,h in staged.items():
        if name in built or name in ("Frozen","Full","TargetCheck","TargetSyntax") or "." in name:
            continue
        p=base/"src"/(name+".lean")
        o.require(sha(p)==h,"staged source changed "+name)
        put(src/p.name,p.read_bytes())
    for name in ["Literal","LiteralCheck","Frozen"]:
        put(src/(name+".lean"),(here/(name+".lean")).read_bytes())
    audit=base/"Replay33.lean"
    o.require(sha(audit)==next(r["result"] for r in steps if r.get("step")=="adapt"
                               and r["phase"]=="end" and r["exit"]==0),"changed replay")
    put(out/"Replay33.lean",audit.read_bytes())
    return steps[0]["id"]

built={}
results={}
def job(name,cmd,deps,product):
    # Each step checks the prior receipt and all artifacts before reuse.
    data=dict(purpose="Literal FC proof and verification, "+name, cmd=[str(x) for x in cmd],
              env=env,inputs=deps,output=str(product) if product else "log")
    result=o.task(work,name,product,data,env)
    results[name]={key:result[key] for key in ("id","start","end","exit","hashes","log_sha256")}
    print(result["end"],name,result["id"],flush=True)
    return result

def build(name):
    if name in built:
        return built[name]
    file=src/(name+".lean")
    deps={str(file):sha(file)}
    for imp in re.findall(r"^(?:public )?(?:meta )?import ([\w.]+)",file.read_text(),re.M):
        if imp==o.ROOT:
            deps.update(original_hashes)
        elif imp in built or (src/(imp+".lean")).is_file():
            deps.update(build(imp))
    obj=lib/(name+".olean")
    result=job(name,[lean,"-j2","-DautoImplicit=false","-R",src,"-o",obj,file],deps,obj)
    built[name]=result["hashes"]
    return built[name]

def audit():
    goal=build("Literal")
    build("LiteralCheck")
    check=work/"runs/LiteralCheck"/results["LiteralCheck"]["id"]/"log"
    shape=(repo/"tarski/root/evidence/target.txt").read_bytes()
    o.require(shape in check.read_bytes() and "literal upstream type and solution checked" in
              check.read_text(),"literal diagnostic")
    checker=out/"Replay33.lean"
    table=out/"audit/declarations.tsv"
    rec=job("kernel",[lean,"-j2","--run",checker,"Literal","OMA.solution","inspect",out/"audit"],
            {str(checker):sha(checker),**goal},table)
    o.require("audit_success target=OMA.solution" in Path(rec["log"]).read_text(),"audit")
    forbidden={target,"TarskiExponentialFunctionProblem.isDecidable_completeTheory_real_orderedField",
               "TarskiExponentialFunctionProblem.isDecidable_completeTheory_realExp_of_realSchanuelConjecture",
               "sorryAx","Lean.ofReduceBool","OMA.conditional"}
    required={"OMA.solution","TarskiDC.macintyre_wilkie","TarskiDC.true_back","TarskiDC.no_escape",
              "OAI.NumberTheory.Transcendence.schanuel","TarskiCross.source","TarskiCross.from_source",
              "FirstOrder.Language.Theory.IsDecidable","FirstOrder.Language.Theory.IsRecursive",
              "TarskiExponentialFunctionProblem.RealSchanuelConjecture"}
    axioms=set()
    with table.open() as f:
        next(f)
        for line in f:
            phase,kind,name,origin,parent,ty,val,unsafe,partial=line.rstrip("\n").split("\t")
            o.require(name not in forbidden and unsafe==partial=="false","excluded constant "+name)
            if kind=="axiom":
                axioms.add(name)
            if phase=="direct":
                required.discard(name)
            if name=="TarskiExponentialFunctionProblem.RealSchanuelConjecture":
                o.require(origin==o.ROOT,"unanticipated Schanuel definition")
    o.require(not required and axioms=={"propext","Classical.choice","Quot.sound"},"root dependencies")
    if not args.nanoda:
        return
    exporter=Path(os.environ["EXPORT33"]).resolve()
    o.require(o.git(exporter,"rev-parse","HEAD").decode().strip()==
              "15f6055e299ad5b89345e533cc2192f4cc00f659","export pin")
    exp=exporter/"Export.lean"
    obj=lib/"Export.olean"
    job("exporter",[lean,"-j2","-R",exporter,"-o",obj,exp],{str(exp):sha(exp)},obj)
    main=exporter/"Main.lean"
    helper=here.parent/"archive.py"
    proof=out/"proof.ndjson.zst"
    r=job("export",[sys.executable,"-IB",helper,"export",proof,lean,"-j2","--run",main,"Literal",
                    "--","OMA.solution"],{str(p):sha(p) for p in (main,helper,obj)}|goal,proof)
    config=json.loads((here.parent/"nanoda.json").read_text())
    o.require(config["pp_declars"][-1]==target,"print list")
    config["pp_declars"][-1]="OMA.solution"
    cfg=out/"nanoda.json"
    put(cfg,(json.dumps(config,indent=2)+"\n").encode())
    binary=Path(os.environ["NANODA"]).resolve()
    v=job("nanoda",[sys.executable,"-IB",helper,"verify",proof,binary,cfg],
          {str(p):sha(p) for p in (helper,proof,binary,cfg)},None)
    log=Path(v["log"]).read_text()
    a=Path(r["log"]).read_text().strip().splitlines()[-1]
    o.require(a.startswith("uncompressed bytes ") and a in log and
              re.search(r"Checked [1-9]\d* declarations with no errors",log) and
              "theorem OMA.solution" in log,"independent check")


work=out/"jobs"
batch=work/str(uuid.uuid4())
batch.mkdir(parents=True)
state=dict(id=batch.name,purpose="Recompile local proof with the literal FC target import",
           command=[sys.executable,*sys.argv],cwd=str(repo),compiler=sha(lean),
           driver=sha(__file__),upstream=str(up),base=str(base),output=str(out),
           pins=sha(up/"pins.json"),preflight=o.status(out))
o.write(batch/"plan.json",state)
state.update(pid=os.getpid(),start=o.utc())
o.write(batch/"started.json",state)
state.update(exit=1)
try:
    packages,original_hashes,state["comparison_id"]=original()
    state["native_id"]=inputs()
    env=dict(HOME=str(out),LEAN_SYSROOT=str(lean.parent.parent),LEAN_NUM_THREADS="2",
             PATH=str(lean.parent)+os.pathsep+os.environ["PATH"],LANG="en_US.UTF-8",
             TMPDIR=str(out/"tmp"),LEAN_PATH=os.pathsep.join(map(str,[lib,up/"lib/lean",*packages])))
    o.write(batch/"environment.json",env)
    audit()
    state.update(exit=0)
finally:
    state.update(end=o.utc(),results=results)
    o.write(batch/"done.json",state)
    print(batch.name,state["end"],"exit",state["exit"],flush=True)

