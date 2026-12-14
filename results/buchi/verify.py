"""Build the standalone Büchi solution, compare the reference, then replay its proof closure.

Requires Python 3.11+, Lean 4.34.1 and a Mathlib-only LEAN_PATH (including
its packages). --oai points at the object directory produced by lean/run.py.
No network access. Original dependency checker runs in with-forms mode.
"""
from pathlib import Path
import argparse
import datetime
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys

here = Path(__file__).resolve().parent
repo = here.parents[1]
src = here / "lean"
checker = repo / "scripts/DependencyReplay.lean"
target = "Buchi.buchi_problem"
units = ["BuchiReference", "BuchiFinish", "BuchiEscape", "BuchiForms", "BuchiLoss",
         "BuchiRadical", "BuchiHeight", "BuchiEquation", "BuchiRoot"]
p = argparse.ArgumentParser(description=__doc__)
p.add_argument("--oai", type=Path, required=True)
p.add_argument("--out", type=Path, required=True)
a = p.parse_args()
os.umask(0o077)
out = a.out.resolve()
oai = a.oai.resolve()
obj = out / "objects"
replay = out / "replay"
lean = Path(shutil.which("lean") or "missing").resolve()
math = [Path(x).resolve() for x in os.environ["LEAN_PATH"].split(os.pathsep) if x]


def require(cond, why):
    if not cond:
        raise RuntimeError(why)


def digest(path):
    with path.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def now():
    return datetime.datetime.now(datetime.timezone.utc).isoformat(timespec="seconds")


def write(name, data):
    tmp = out / (name + ".part")
    tmp.write_text(json.dumps(data, indent=2, sort_keys=True) + "\n")
    tmp.replace(out / name)


def sources():
    files = [src / (m + ".lean") for m in units + ["CompareBuchi"]]
    files += [checker, Path(__file__).resolve(), repo / "lean/closure.json",
              repo / "lean/run.py", repo / "lean/SHA256SUMS"]
    return {str(f.relative_to(repo)): digest(f) for f in files}


def objects():
    closure = json.loads((repo / "lean/closure.json").read_text())
    stamps = {}
    for m, meta in closure["modules"].items():
        objfile = oai / Path(*m.split(".")).with_suffix(".olean")
        rec = json.loads((oai / "records" / (m + ".json")).read_text())
        require(rec["exit"] == 0 and rec["module"] == m and
                rec["source_sha256"] == meta["sha256"] and
                rec["olean_sha256"] == digest(objfile), "source or cache mismatch " + m)
        for path in sorted(objfile.parent.glob(objfile.name + "*")):
            if not path.name.endswith(".hash"):
                stamps[str(path.relative_to(oai))] = digest(path)
    return stamps


require(lean.is_file() and any((x / "Mathlib/Data/Nat/PrimeFin.olean").is_file() for x in math),
        "need Lean 4.34.1 in PATH and pinned Mathlib in LEAN_PATH")
require(not any((x / "OAI").exists() or any(x.glob("Buchi*.olean")) for x in math),
        "supply only Mathlib and its packages in LEAN_PATH")
require(not any(oai.glob("Buchi*.olean")), "unexpected candidate in upstream cache")
out.mkdir(parents=True, exist_ok=False)
for d in [obj, replay, out / "tmp", out / "home"]:
    d.mkdir()
os.environ.update(HOME=str(out / "home"), TMPDIR=str(out / "tmp"), LEAN_NUM_THREADS="2",
                  XDG_CACHE_HOME=str(out / "home/.cache"))
data = {"id": out.name, "start": now(), "purpose": "standalone Büchi proof and replay",
        "target": target, "sources": sources(), "lean_sha256": digest(lean), "stages": []}
write("receipt.json", data)
write("invocation.json", {"argv": sys.argv, "cwd": str(Path.cwd()), "lean": str(lean),
                          "math": [str(x) for x in math], "oai": str(oai), "output": str(out)})


def run(label, cmd, cwd=src, paths=None):
    log = out / (label + ".log")
    env = os.environ.copy()
    env["LEAN_PATH"] = os.pathsep.join(str(x) for x in (math if paths is None else paths))
    step = {"stage": label, "start": now()}
    data["stages"].append(step)
    write("receipt.json", data)
    write(label + ".command.json", {"cmd": list(map(str, cmd)), "cwd": str(cwd),
                                   "path": env["LEAN_PATH"], "output": str(log)})
    print(data["id"], step["start"], label, flush=True)
    with log.open("xb") as f:
        rc = subprocess.run(cmd, cwd=cwd, env=env, stdout=f, stderr=subprocess.STDOUT).returncode
    text = log.read_text()
    step.update(end=now(), exit=rc, log_sha256=digest(log))
    write("receipt.json", data)
    require(rc == 0 and "sorryAx" not in text and "declaration uses 'sorry'" not in text,
            f"{label} failed\n{text[-3000:]}")
    return text


def verify():
    data["version"] = run("version", [lean, "--version"]).strip()
    require("version 4.34.1," in data["version"], data["version"])
    run("pins", [sys.executable, "-IB", "lean/run.py", "--verify-only"], cwd=repo)
    cache = objects()
    write("oai-objects.json", cache)
    data.update(oai_oleans=sum(f.endswith(".olean") for f in cache),
                oai_inventory_sha256=digest(out / "oai-objects.json"))
    paths = [obj, oai] + math
    flags = [lean, "-j2", "-DautoImplicit=false", "-DwarningAsError=true"]
    for m in units:
        f = obj / (m + ".olean")
        log = run(m, flags + ["-o", f, m + ".lean"],
                  paths=math if m == "BuchiReference" else paths)
        data["stages"][-1]["olean_sha256"] = digest(f)
    for n in [target, "Buchi.of_finite_B27", "Buchi.finite_long_blocks"]:
        require(f"'{n}' depends on axioms: [propext, Classical.choice, Quot.sound]" in log,
                "axiom inventory " + n)
    comparison = run("comparison", flags + ["--run", "CompareBuchi.lean", "BuchiFinish"], paths=paths)
    require("correspondence_success theorem=" + target + " origin=BuchiRoot" in comparison,
            "missing reference verdict")
    text = run("kernel", [lean, "-j2", "--run", checker, "BuchiRoot", target,
                          "with-forms", replay], paths=paths)
    for key in ["kernel_start empty=0 trust=0", "kernel_success checked=",
                "audit_success target=" + target, "uniformFormsBound_direct=true",
                "axioms=#[propext, Classical.choice, Quot.sound]"]:
        require(key in text, "missing kernel receipt field " + key)
    deps = (replay / "declarations.tsv").read_text()
    for n in ["Buchi.Forms.height_bound", "Buchi.finite_badPairs_of_polynomial_escape",
              "Buchi.isBuchi_card_add", "Buchi.Forms.equation"]:
        require(re.search(r"^direct\ttheorem\t" + re.escape(n) + r"\t", deps, re.M), n)
    data["replay_sha256"] = {f.name: digest(f) for f in replay.glob("*.tsv")}
    require(sources() == data["sources"] and objects() == cache and digest(lean) == data["lean_sha256"],
            "changed inputs")
    for step in data["stages"]:
        if "olean_sha256" in step:
            require(step["olean_sha256"] == digest(obj / (step["stage"] + ".olean")),
                    "changed object " + step["stage"])
    print(comparison.splitlines()[-1], text[-1100:], sep="\n", flush=True)


try:
    verify()
except BaseException:
    data.update(end=now(), result="incomplete")
    raise
else:
    data.update(end=now(), result="PASS")
    print(data["id"], data["end"], data["result"], flush=True)
finally:
    write("receipt.json", data)
