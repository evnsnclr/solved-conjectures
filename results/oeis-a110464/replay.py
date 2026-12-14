"""Replay a completed A110464 build in a fresh zero-trust Lean kernel."""
import argparse
import csv
import datetime
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import uuid

if not __debug__:
    sys.exit("Assertions required")
os.umask(0o077)
here = Path(__file__).resolve().parent
root = here.parents[1]
target = "OMA.S_oeis_a110464.main"
axioms = {"propext", "Classical.choice", "Quot.sound"}


def now():
    return datetime.datetime.now(datetime.timezone.utc).isoformat()


def sha(p):
    with p.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def save(p, data):
    with p.open("x") as f:
        json.dump(data, f, sort_keys=True, indent=2)
        f.write("\n")


def check_build():
    assert b["target"] == target and b["output"] == str(build)
    assert sha(Path(b["lean"])) == b["lean_sha"]
    assert sha(manifest) == record["build"]
    assert b["search"].split(os.pathsep)[:2] == [str(app), b["graph"]]
    assert sha(Path(b["graph"]) / "records/result.json") == b["graph_receipt"]
    assert sha(Path(b["mathlib"]) / ".lake/build/lib/lean/Mathlib.olean") == b["validation"]["mathlib_object"]
    assert sha(build / "Compare.log") == b["axiom_log"]
    for name, h in b["sources"].items():
        assert sha(root / name) == h, name
    assert b["objects"] == {str(p.relative_to(app)): sha(p) for p in app.rglob("*") if p.is_file()}


def check_replay():
    report = log.read_text()
    for text in ("alaoglu_erdos_type_matches_reduction=true", "preflight_success",
                 "four_exponentials_conjecture_direct=true in_full_closure=true",
                 f"audit_success target={target} mode=final"):
        assert text in report, text
    n = int(re.search(r"kernel_start empty=0 trust=0 declarations=(\d+)", report)[1])
    assert f"kernel_success checked={n} generated_extras=0 " in report
    counts = re.search(r"closure_size=(\d+) direct=(\d+) additional_support=(\d+) modules=(\d+) oai_decls=(\d+)", report)
    size, direct, support, modules, oai = map(int, counts.groups())
    assert size == n == direct + support
    inventory = out / "declarations.tsv"
    origins = out / "modules.tsv"
    with inventory.open() as f:
        rows = list(csv.DictReader(f, delimiter="\t", quoting=csv.QUOTE_NONE))
    assert len(rows) == len({r["name"] for r in rows}) == n
    assert rows[0]["name"] == target and rows[0]["module"] == "OddCA"
    assert {r["name"] for r in rows if r["kind"] == "axiom"} == axioms
    assert all(r["unsafe"] == r["partial"] == "false" for r in rows)
    assert all(r["module"] not in {"Endpoint", "Reference", "Compare", "Replay"} for r in rows)
    assert sum(r["phase"] == "direct" for r in rows) == direct
    assert sum(r["module"].startswith("OAI.") for r in rows) == oai
    assert len({r["module"] for r in rows}) == len(origins.read_text().splitlines()) == modules
    return dict(declarations=n, direct=direct, support=support, modules=modules, oai=oai,
                axioms=sorted(axioms), inventory=sha(inventory), origins=sha(origins))


parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--build", type=Path, required=True)
parser.add_argument("--out", type=Path, required=True)
args = parser.parse_args()
build, out = args.build.resolve(), args.out.resolve()
assert out.is_relative_to(root) and not out.is_relative_to(build)
manifest = build / "build.json"
app = build / "application"
b = json.loads(manifest.read_text())
out.mkdir(parents=True)
(out / "tmp").mkdir()
log = out / "native.log"
cmd = [b["lean"], "-j2", "--run", "Replay.lean", "OddCA", target, "final", str(out)]
env = dict(os.environ, LEAN_NUM_THREADS="2", LEAN_PATH=b["search"], TMPDIR=str(out / "tmp"))
cwd = here / "lean"
record = dict(id=uuid.uuid4().hex, purpose="Full dependency audit and empty kernel replay",
              target=target, build=sha(manifest), manifest=str(manifest), cmd=cmd,
              start=now(), cwd=str(cwd), output=str(out), path=b["search"],
              runner=sha(Path(__file__)), invocation=sys.orig_argv)
save(out / "plan.json", record)
check_build()
print(record["id"], record["start"], cmd, flush=True)
with log.open("xb") as f:
    p = subprocess.Popen(cmd, env=env, cwd=cwd, stdout=f, stderr=subprocess.STDOUT)
    record.update(pid=p.pid, launched=now())
    save(out / "launch.json", record)
    record.update(rc=p.wait(), end=now())
record.update(log=sha(log))
save(out / "end.json", record)
print(log.read_text()[-1500:], flush=True)
assert record["rc"] == 0
check_build()
summary = check_replay()
save(out / "pass.json", dict(**record, **summary, verdict="PASS"))
print("PASS", target, summary)
