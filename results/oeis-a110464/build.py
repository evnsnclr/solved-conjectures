"""Build the A110464 application and its independent comparison in a fresh directory.

Use the A000705 graph validator and rebuild the six AE application modules.
Omit --graph to build the 800 modules from scratch. Requires Python 3.11+.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
import datetime
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import uuid

if not __debug__:
    sys.exit("Run with assertions enabled")
os.umask(0o077)
here = Path(__file__).resolve().parent
root = here.parents[1]
src = here / "lean"
prior = here.parent / "ramanujan-oeis-a000705" / "lean"
ae = here.parent / "alaoglu-erdos" / "lean"
target = "OMA.S_oeis_a110464.main"
base = ["AE/Reduction", "AE/Original", "AE/JointFour", "AE/FourExponentials",
        "AE/H1", "AlaogluErdos"]
local = ["CAFormula", "Definition", "OddDomain", "Support", "Reference", "Endpoint"]
finish = ["OddCA", "Compare"]


def now():
    return datetime.datetime.now(datetime.timezone.utc).isoformat()


def sha(path):
    with path.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def save(path, data):
    with path.open("x") as f:
        json.dump(data, f, sort_keys=True, indent=2)
        f.write("\n")


def inventory(folder):
    return {str(f.relative_to(folder)): sha(f) for f in sorted(folder.rglob("*")) if f.is_file()}


def run(name, cmd, cwd):
    log = out / (name + ".log")
    rec = dict(id=run_id + "/" + name, start=now(), cmd=list(map(str, cmd)),
               path=env["LEAN_PATH"], cwd=str(cwd), output=str(log))
    save(out / (name + ".start.json"), rec)
    print(rec["start"], rec["id"], flush=True)
    with log.open("xb") as f:
        p = subprocess.Popen(cmd, env=env, cwd=cwd, stdout=f, stderr=subprocess.STDOUT)
        rec.update(pid=p.pid, launched=now())
        save(out / (name + ".pid.json"), rec)
        rec.update(rc=p.wait(), end=now())
    rec.update(log=sha(log))
    save(out / (name + ".end.json"), rec)
    text = log.read_text()
    if rec["rc"] or name in ("Compare", "validate"):
        print(text[-4000:], flush=True)
    if rec["rc"] or "declaration uses 'sorry'" in text or "sorryAx" in text:
        raise RuntimeError(f"See {log}")
    return text


def compile_modules(names, folder):
    for name in names:
        obj = app / (name + ".olean")
        result = run(name.replace("/", "."), [lean, "-j1", "-DautoImplicit=false",
                     "-o", obj, name + ".lean"], folder)
        assert obj.is_file()
        if name == "Compare":
            reports = re.findall(r"'([^']+)' depends on axioms: \[([^\]]+)\]", result)
            expected = {target, "OddCA.shared", "OddCA.include_one", "OddCA.maxExp_of_odd",
                        "OddCA.no_two_ties", "Independent110464.type_eq",
                        "Independent110464.equivalence", "Independent110464.verified"}
            assert {n for n, _ in reports} == expected and len(reports) == len(expected)
            for n, ax in reports:
                assert set(ax.split(", ")) == {"propext", "Classical.choice", "Quot.sound"}, n


parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--mathlib", required=True, type=Path)
parser.add_argument("--graph", type=Path)
parser.add_argument("--out", required=True, type=Path)
args = parser.parse_args()
out = args.out.resolve()
app = out / "application"
ml = args.mathlib.resolve()
graph = args.graph.resolve() if args.graph else out / "openai"
assert out.is_relative_to(root) and not out.is_relative_to(ml)
assert not args.graph or not out.is_relative_to(graph)
out.mkdir(parents=True)
(out / "tmp").mkdir()
(app / "AE").mkdir(parents=True)
lean = Path(shutil.which("lean"))
env = dict(os.environ, LEAN_NUM_THREADS="1", LEAN_PATH="", TMPDIR=str(out / "tmp"))
run_id = uuid.uuid4().hex
inputs = [Path(__file__).resolve(), prior / "reproduce.py", prior / "rebuild.py",
          prior / "selected.json", prior / "lake-manifest.json", prior / "lean-toolchain",
          prior / "lakefile.toml", src / "Replay.lean"]
inputs += [ae / (n + ".lean") for n in base]
inputs += [src / (n + ".lean") for n in local + finish]
sources = {str(f.relative_to(root)): sha(f) for f in inputs}
assert sha(prior / "selected.json") == sha(ae / "selected.json")
assert all(sha(ae / (n + ".lean")) == sha(prior / (n + ".lean")) for n in base)
for f in inputs:
    if f.suffix == ".lean" and f.name != "Replay.lean":
        assert not re.search(r"\b(?:sorry|admit|native_decide|axiom)\b", f.read_text()), f
plan = dict(id=run_id, purpose="Rebuild AE and A110464 and check statement correspondence",
            start=now(), cwd=os.getcwd(), cmd=sys.argv, lean=str(lean), lean_sha=sha(lean),
            target=target, sources=sources, graph=str(graph), mathlib=str(ml),
            output=str(out), free=shutil.disk_usage(out).free, cpus=os.cpu_count(),
            load=os.getloadavg())
save(out / "plan.json", plan)
if not args.graph:
    run("inspect", [sys.executable, "-IB", "reproduce.py", "--inspect", "--mathlib", ml,
                    "--out", out / "inspect"], prior)
    env["LEAN_PATH"] = json.loads((out / "inspect/plan.json").read_text())["search"]
    run("graph", [sys.executable, "-IB", "rebuild.py", "--workers", "2", "--out", graph], prior)
run("validate", [sys.executable, "-IB", "reproduce.py", "--inspect", "--mathlib", ml,
                 "--graph", graph, "--out", out / "validation"], prior)
audit = json.loads((out / "validation/plan.json").read_text())
assert audit["manifest"] == sha(prior / "selected.json")
env["LEAN_PATH"] = os.pathsep.join([str(app), str(graph), audit["search"]])
with ThreadPoolExecutor(max_workers=2) as pool:
    tasks = [pool.submit(compile_modules, base, ae), pool.submit(compile_modules, local, src)]
    for task in tasks:
        task.result()
compile_modules(finish, src)
assert all(sha(root / f) == h for f, h in sources.items())
save(out / "build.json", dict(plan, end=now(), search=env["LEAN_PATH"], objects=inventory(app),
     validation=audit, graph_receipt=sha(graph / "records/result.json"),
     axiom_log=sha(out / "Compare.log")))
print("Build and reference comparison passed. Replay separately.", flush=True)
