"""Export just the solution and check the stream with an independent Rust kernel.

Derived from the configuration and stream checks in solved-conjectures/scripts.
Use an existing verify.py run after its comparison stage. Reads the upstream
and Mathlib paths from that local invocation record. Never modifies the run.
"""
import argparse
import datetime
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

args = argparse.ArgumentParser(description=__doc__)
for opt in ["run", "exporter", "nanoda", "out"]:
    args.add_argument("--" + opt, type=Path, required=True)
ns = args.parse_args()
run, exporter, nanoda, out = (x.resolve() for x in (ns.run, ns.exporter, ns.nanoda, ns.out))
os.umask(0o077)
target = "Buchi.buchi_problem"
wanted = [target, "Buchi.IsBuchi", "Buchi.finite_long_blocks", "Buchi.Forms.equation",
          "OAI.NumberTheory.Vojta.Unbounded.LinearForms.uniformFormsBound"]
repo = Path(__file__).resolve().parents[2]
zstd = Path(shutil.which("zstd") or "missing").resolve()


def require(cond, why):
    if not cond:
        raise RuntimeError(why)


def digest(f):
    with f.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def now():
    return datetime.datetime.now(datetime.timezone.utc).isoformat(timespec="seconds")


def save():
    (out / "receipt.part").write_text(json.dumps(record, indent=2, sort_keys=True) + "\n")
    (out / "receipt.part").replace(out / "receipt.json")


def check_inputs():
    hashes = {}
    for stage in receipt["stages"]:
        if "olean_sha256" in stage:
            name = stage["stage"]
            hashes[name] = digest(run / "objects" / (name + ".olean"))
            require(stage["exit"] == 0 and hashes[name] == stage["olean_sha256"], name)
    require("BuchiRoot" in hashes, "no built root")
    return hashes


invocation = json.loads((run / "invocation.json").read_text())
receipt = json.loads((run / "receipt.json").read_text())
require(receipt["target"] == target and invocation["output"] == str(run) and
        any(x["stage"] == "comparison" and x["exit"] == 0 for x in receipt["stages"]),
        "need a verified statement and the original local run")
config = json.loads((repo / "scripts/config.json").read_text())
config["pp_declars"] = wanted
require(config["permitted_axioms"] == ["propext", "Classical.choice", "Quot.sound"]
        and config["unpermitted_axiom_hard_error"] and not config["unsafe_permit_all_axioms"]
        and config["unknown_pp_declar_hard_error"] and config["use_stdin"]
        and config["pp_output_path"] == "printed.txt", "wrong checker configuration")
out.mkdir(parents=True, exist_ok=False)
(out / "tmp").mkdir()
(out / "home").mkdir()
archive = out / "proof.ndjson.zst"
env = os.environ.copy()
env.update(LEAN_SYSROOT=str(Path(invocation["lean"]).parents[1]),
           LEAN_PATH=os.pathsep.join([str(run / "objects"), invocation["oai"]] + invocation["math"]),
           LEAN_NUM_THREADS="2", HOME=str(out / "home"), TMPDIR=str(out / "tmp"))
(out / "config.json").write_text(json.dumps(config, indent=2) + "\n")
(out / "invocation.json").write_text(json.dumps({"args": sys.argv, "cwd": str(Path.cwd()),
                                                "lean_path": env["LEAN_PATH"]}, indent=2) + "\n")
inputs = [exporter, nanoda, zstd, Path(__file__).resolve(), out / "config.json"]
record = {"id": out.name, "input_run": receipt["id"], "target": target, "start": now(),
          "binaries_and_config": {x.name: digest(x) for x in inputs}, "objects": check_inputs()}
save()


def pipe(first, second, label):
    record[label] = {"start": now()}
    save()
    print(record["id"], label, record[label]["start"], flush=True)
    with (out / (label + ".log")).open("xb") as log:
        one = subprocess.Popen(first, cwd=out, env=env, stdout=subprocess.PIPE, stderr=log)
        two = subprocess.Popen(second, cwd=out, env=env, stdin=one.stdout, stdout=log, stderr=log)
        one.stdout.close()
        rc2, rc1 = two.wait(), one.wait()
    record[label].update(exit=[rc1, rc2], end=now(), log=digest(out / (label + ".log")))
    save()
    require(rc1 == rc2 == 0, f"{label} exited {rc1}, {rc2}")


try:
    pipe([exporter, "BuchiRoot", "--", target], [zstd, "-T1", "-3", "-q", "-o", archive], "export")
    require(not (out / "export.log").read_text().strip(), "exporter diagnostics")
    record.update(archive_sha256=digest(archive), archive_bytes=archive.stat().st_size)
    (out / "printed.txt").touch(exist_ok=False)
    pipe([zstd, "-qdc", archive], [nanoda, "config.json"], "check")
    m = re.fullmatch(r"Checked (\d+) declarations with no errors\s*", (out / "check.log").read_text())
    require(m, "missing kernel verdict")
    printed = (out / "printed.txt").read_text()
    require(all(x in printed for x in wanted + config["permitted_axioms"]), "missing declaration")
    require(check_inputs() == record["objects"] and digest(archive) == record["archive_sha256"] and
            all(digest(x) == record["binaries_and_config"][x.name] for x in inputs), "changed input")
    record.update(checked=int(m[1]), printed_sha256=digest(out / "printed.txt"), result="PASS")
    print(record["id"], "PASS", record["checked"], flush=True)
finally:
    record.update(end=now())
    save()
