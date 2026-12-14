"""Frozen Lean 4.33.1 replay. Run from the root of this checkout, offline."""
import argparse
from contextlib import ExitStack
from datetime import datetime, timezone
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import resource
import shutil
import subprocess
import sys
from uuid import uuid4

here = Path(__file__).resolve().parent
repo = here.parent
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("output", type=Path, help="a fresh directory under build/")
parser.add_argument("--prepare-only", action="store_true")
parser.add_argument("--target",
                    help="module:declaration to replay from trust zero")
parser.add_argument("--solution", type=Path,
                    help="check the full proof using Schanuel.solution.ndjson.zst")
parser.add_argument("--all", action="store_true", help="elaborate the supplementary modules too")
parser.add_argument("--nanoda", action="store_true", help="export the listed roots to Nanoda")
args = parser.parse_args()
native = here / "native"
positive = "Full:TarskiExponentialFunctionProblem.tarski_exponential_function_problem"
if args.solution:
    if args.target and args.target != positive:
        parser.error("--solution checks the unconditional root")
    args.target = positive
    args.solution = args.solution.resolve()
    if not args.prepare_only and not args.solution.is_file():
        parser.error("missing MIT solution archive")
elif args.target is None:
    args.target = "Root:TarskiDC.of_semantic"
out = args.output.resolve()
if not any((repo / d).resolve() in out.parents for d in ("build",)):
    parser.error("choose a fresh local build directory")
out.mkdir(parents=True)
src = out / "src"
module, decl = args.target.split(":")
env = os.environ.copy()
runid = str(uuid4())

def now():
    return datetime.now(timezone.utc).isoformat()

def sha(f):
    h = sha256()
    with f.open("rb") as stream:
        for chunk in iter(lambda: stream.read(1024 * 1024), b""):
            h.update(chunk)
    return h.hexdigest()

def record(phase, **data):
    with (out / "run.jsonl").open("a") as f:
        print(json.dumps(dict(id=runid, time=now(), phase=phase, **data)), file=f)

def run(name, cmd, inputs, dest=None, stdin=None, capture=False):
    cmd = [str(x) for x in cmd]
    log = out / (name + ".log")
    dest = dest or log
    free = shutil.disk_usage(out).free
    jobs = subprocess.check_output(["ps","-axo","pid,ppid,comm"], text=True)
    record("plan", step=name, purpose="Prepare and verify " + name, cwd=str(repo),
           command=cmd, inputs={str(f):sha(f) for f in inputs}, output=str(dest), log=str(log),
           stdin=str(stdin) if stdin else None, free=free, load=os.getloadavg(),
           jobs=[s for s in jobs.splitlines() if s.endswith(("/lean", "/lake", "/nanoda_bin",
                 "/raw-rebuild", "/kernel-check"))])
    if free < (4 << 30):
        raise SystemExit("Insufficient free space")
    print(now(), name, flush=True)
    with ExitStack() as stack:
        f = stack.enter_context(log.open("xb"))
        source = stack.enter_context(stdin.open("rb")) if stdin else subprocess.DEVNULL
        output = stack.enter_context(dest.open("xb")) if capture else f
        proc = subprocess.Popen(cmd, cwd=repo, env=env,
                                stdin=source, stdout=output, stderr=f)
        record("start", step=name, pid=proc.pid)
        code = proc.wait()
    record("end", step=name, pid=proc.pid, exit=code,
           result=sha(dest) if dest.is_file() else None, log=sha(log))
    if code or not dest.exists():
        raise SystemExit(f"{name} failed, see {log}")

run("prepare", [sys.executable, "-IB", here / "prepare.py", src],
    [Path(__file__).resolve(), here / "prepare.py", *sorted((here / "upstream").rglob("*.lean"))])
for folder in ("lead", "proof", "contract", "cuts", "ax", "valued"):
    for path in sorted((here / folder).glob("*.lean")):
        if (src / path.name).exists():
            raise ValueError(path.name)
        shutil.copyfile(path, src / path.name)
shutil.copyfile(here / "formal/Countable.lean", src / "Countable.lean")
if args.solution:
    for path in [*sorted((native / "lean").glob("*.lean")), here / "root/TargetSyntax.lean"]:
        if (src / path.name).exists():
            raise ValueError(path.name)
        shutil.copyfile(path, src / path.name)
run("adapt", [sys.executable, here / "adapt.py", out / "Replay33.lean"],
    [here / "adapt.py",repo / "scripts/DependencyReplay.lean"], out / "Replay33.lean")
sources = {".".join(p.relative_to(src).with_suffix("").parts):p for p in sorted(src.rglob("*.lean"))}
record("prepared", sources={k:sha(p) for k,p in sources.items()})
if args.prepare_only:
    sys.exit(0)

def revision(path, expected):
    actual = subprocess.check_output(["git", "-C", str(path), "rev-parse", "HEAD"], text=True).strip()
    if actual != expected:
        raise ValueError((path, expected, actual))

fc = Path(env["FC"]).resolve()
revision(fc, "9097e2f90e66d2f6244209cb1c07f7120d17ec53")
libraries = [src]
for package in json.loads((here / "upstream/fc-manifest.json").read_text())["packages"]:
    d = fc / ".lake/packages" / package["name"]
    revision(d, package["rev"])
    libraries.append(d / ".lake/build/lib/lean")
lean = Path(env["LEAN33"]).resolve()
version = subprocess.check_output([lean, "--version"], text=True)
if "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" not in version:
    raise ValueError(version)
env["LEAN_SYSROOT"] = str(lean.parent.parent)
env["PATH"] = str(lean.parent) + os.pathsep + env["PATH"]
env["LEAN_PATH"] = os.pathsep.join(map(str,libraries))
env["LEAN_NUM_THREADS"] = "2"
record("environment", lean=version, executable=sha(lean), lean_path=env["LEAN_PATH"])

def schanuel(signature):
    soft, hard = resource.getrlimit(resource.RLIMIT_STACK)
    limit = 65520 * 1024
    launch = []
    if soft != resource.RLIM_INFINITY and soft < limit:
        # CPython on macOS can reject raising its own main thread stack
        # even below the hard limit. Set the soft limit in the child only.
        kb = (min(limit,hard) if hard != resource.RLIM_INFINITY else limit) // 1024
        launch = ["/bin/sh","-c",'ulimit -S -s "$1" && shift && exec "$@"',"stack",kb]
    packer = native / "pack.py"
    suffix = native / "raw-suffix.ndjson.zst"
    packed = out / "combined.pack"
    run("pack", [sys.executable,"-IB",packer,args.solution,suffix,packed],
        [packer,args.solution,suffix], packed)
    source = native / "RawImport.lean"
    cfile = out / "RawImport.c"
    exe = out / "raw-rebuild"
    compiler = lean.parent / "leanc"
    run("reader",[lean,"-j2","-DautoImplicit=false","-R",native,"-c",cfile,source],
        [source,lean],cfile)
    run("link",[compiler,"-O2","-o",exe,cfile],[cfile,compiler],exe)
    dest = src / "NativeSchanuel.olean"
    if sha(packed) != "c3cc1c59a51fd09a1cb1a335bef0521b93679d6aff66a9423225f77aad1cbb83":
        raise ValueError("wrong packed input")
    run("NativeSchanuel",[*launch,exe,packed,dest],[exe,packed,signature],dest)
    return dest

built = {}
def build(m):
    if m in built:
        return built[m]
    if args.solution and m == "NativeSchanuel":
        built[m] = schanuel(build("RawSignature"))
        return built[m]
    p = sources[m]
    deps = re.findall(r"^(?:public )?(?:meta )?import ([\w.]+)",p.read_text(),re.M)
    inputs = [p] + [build(d) for d in deps if d in sources or d == "NativeSchanuel"]
    obj = p.with_suffix(".olean")
    run(m,[lean,"-j2","-DautoImplicit=false","-R",src,"-o",obj,p],inputs,obj)
    built[m] = obj
    return obj

if args.solution:
    build("NativeSchanuel")
root = build(module)
if args.solution:
    build("TargetCheck")
    if sha(out / "TargetSyntax.log") != "2210d466bfaa3b25ea8e8c5b7b1f3255803cd9067de988bd0550b353a16399bb":
        raise ValueError("unexpected elaborated target")
    if "unconditional target verified with all arguments" not in (out / "TargetCheck.log").read_text():
        raise ValueError("missing target verification")
audit = out / "audit"
audit.mkdir()
run("kernel",[lean,"-j2","--run",out/"Replay33.lean",module,decl,"inspect",audit],
    [out/"Replay33.lean",root],audit/"declarations.tsv")
if args.all:
    for m in sources:
        build(m)
if args.nanoda:
    cert = native if args.solution else here
    spec = cert / "roots.json"
    roots = json.loads(spec.read_text())
    exporter = Path(env["EXPORT33"]).resolve()
    revision(exporter, "15f6055e299ad5b89345e533cc2192f4cc00f659")
    export = src / "Export.olean"
    run("exporter",[lean,"-j2","-R",exporter,"-o",export,exporter/"Export.lean"],
        [exporter/"Export.lean"],export)
    imports = [build(m) for m in roots["modules"]]
    main = exporter / "Main.lean"
    export_cmd = [lean,"-j2","--run",main,*roots["modules"],"--",*roots["declarations"]]
    config = cert / "nanoda.json"
    checker = Path(env["NANODA"]).resolve()
    if args.solution:
        data = out / "proof.ndjson.zst"
        stream = native / "archive.py"
        run("proof",[sys.executable,"-IB",stream,"export",data,*export_cmd],
            [stream,main,export,spec,*imports],data)
        run("nanoda",[sys.executable,"-IB",stream,"verify",data,checker,config],
            [stream,checker,config,data])
        a = (out/"proof.log").read_text().strip().splitlines()[-1]
        b = (out/"nanoda.log").read_text()
        if not a.startswith("uncompressed bytes ") or a not in b or not re.search(
                r"Checked [1-9]\d* declarations with no errors", b):
            raise ValueError("incomplete independent verification")
    else:
        data = out / "proof.ndjson"
        run("proof",export_cmd,[main,export,spec,*imports],data,capture=True)
        run("nanoda",[checker,config],[checker,config,data],stdin=data)
record("complete")
