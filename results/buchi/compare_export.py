"""Compare the proof checked by Nanoda with a separate export of the sealed statement."""
import argparse
import datetime
import importlib.util
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

repo = Path(__file__).resolve().parents[2]
script = repo / "scripts/terms.py"
spec = importlib.util.spec_from_file_location("terms", script)
terms = importlib.util.module_from_spec(spec)
spec.loader.exec_module(terms)
if not __debug__:
    raise ValueError("scripts/terms.py requires assertions")
p = argparse.ArgumentParser(description=__doc__)
for opt in ["run", "proof", "exporter", "out"]:
    p.add_argument("--" + opt, required=True, type=Path)
a = p.parse_args()
run, proof, exporter, out = (x.resolve() for x in (a.run, a.proof, a.exporter, a.out))
os.umask(0o077)
inv = json.loads((run / "invocation.json").read_text())
lean = json.loads((run / "receipt.json").read_text())
nano = json.loads((proof / "receipt.json").read_text())
root = "Buchi.buchi_problem"
ref = "BuchiReference"
archive = proof / "proof.ndjson.zst"
challenge = out / "reference.ndjson.zst"
digest = terms.digest
zstd = Path(shutil.which("zstd") or "missing").resolve()
obj = run / "objects"
source = repo / "results/buchi/lean/BuchiReference.lean"
assert lean["result"] == nano["result"] == "PASS"
assert lean["id"] == nano["input_run"] and lean["target"] == nano["target"] == root
assert str(run) == inv["output"]
assert digest(source) == lean["sources"][str(source.relative_to(repo))]
assert digest(exporter) == nano["binaries_and_config"]["lean4export"]
assert digest(zstd) == nano["binaries_and_config"]["zstd"]
assert digest(archive) == nano["archive_sha256"]
assert digest(obj / (ref + ".olean")) == nano["objects"][ref]


def now():
    return datetime.datetime.now(datetime.timezone.utc).isoformat(timespec="seconds")


def save():
    (out / "tmp.json").write_text(json.dumps(r, sort_keys=True, indent=2) + "\n")
    (out / "tmp.json").replace(out / "receipt.json")


out.mkdir(parents=True, exist_ok=False)
for d in ("tmp", "home"):
    (out / d).mkdir()
r = {"id": out.name, "start": now(), "target": root, "inputs": {
    "lean_receipt": digest(run / "receipt.json"), "nanoda_receipt": digest(proof / "receipt.json"),
    "terms.py": digest(script), "compare_export.py": digest(Path(__file__)),
    "reference_object": nano["objects"][ref], "proof": nano["archive_sha256"]}}
save()
env = os.environ.copy()
env.update(LEAN_SYSROOT=str(Path(inv["lean"]).parents[1]), HOME=str(out / "home"),
           LEAN_PATH=os.pathsep.join([str(obj)] + inv["math"]), TMPDIR=str(out / "tmp"),
           LEAN_NUM_THREADS="2", XDG_CACHE_HOME=str(out / "home/.cache"))
names = [ref + "." + s for s in ("Statement", "OffByOne", "Fixed27")]
cmd = [str(exporter), ref, "--", *names]
compress = [str(zstd), "-T1", "-3", "-q", "-o", str(challenge)]
(out / "invocation.json").write_text(json.dumps(dict(args=sys.argv, cwd=str(Path.cwd()),
    export=cmd, compress=compress, path=env["LEAN_PATH"]), indent=2) + "\n")
with (out / "export.log").open("xb") as log:
    first = subprocess.Popen(cmd, stdout=subprocess.PIPE, stderr=log, cwd=out, env=env)
    second = subprocess.Popen(compress, stdin=first.stdout, stdout=log, stderr=log, cwd=out, env=env)
    first.stdout.close()
    rc2, rc1 = second.wait(), first.wait()
r.update(export_exit=[rc1, rc2], reference_sha256=digest(challenge))
save()
assert rc1 == rc2 == 0 and not (out / "export.log").read_bytes()
# Apply the sole renaming only to constant references in the reference stream.
terms.ALIASES = {(ref, "IsBuchi"): ("Buchi", "IsBuchi")}
expected = terms.compute(challenge)
terms.ALIASES = {}
candidate = terms.compute(archive)
assert len(candidate) == nano["checked"]
assert not any(n.startswith(ref + ".") for n in candidate)
assert "Buchi.IsBuchi" not in expected
assert all(expected[n][0] == "def" for n in [ref + ".IsBuchi", *names])
pred = candidate["Buchi.IsBuchi"]
assert pred[0] == "def" and pred[2] and pred[1:3] == expected[ref + ".IsBuchi"][1:3]
kind, ty, value, _ = candidate[root]
assert kind == "thm" and value
types = [expected[n][2] for n in names]
assert all(types) and ty == types[0] and len(set(types)) == 3
shared = candidate.keys() & expected.keys()
assert {"Int", "Nat", "IsSquare", "Finset.range"} <= shared
assert all(candidate[n] == expected[n] for n in shared)
assert digest(archive) == r["inputs"]["proof"] and digest(challenge) == r["reference_sha256"]
assert digest(obj / (ref + ".olean")) == r["inputs"]["reference_object"]
r.update(end=now(), result="PASS", shared=len(shared), proof_declarations=len(candidate),
         reference_declarations=len(expected), predicate_type=pred[1], predicate_body=pred[2],
         theorem_type=ty, theorem_body=value, reference_bodies=dict(zip(names, types)))
save()
print(out.name, r["result"], r["shared"], "common declarations", flush=True)
