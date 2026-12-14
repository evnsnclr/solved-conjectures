"""Compare every exported declaration name and kind with Lean's closure inventory.

The A000705 term reader also computes normalized fingerprints. These are
bookkeeping checks. Lean checks type equality and both kernels check proofs.
"""
import argparse
import csv
import datetime
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import sys
import uuid

if not __debug__:
    sys.exit("Assertions required")
here = Path(__file__).resolve().parent
reader = here.parent / "ramanujan-oeis-a000705/certificate/terms.py"
spec = importlib.util.spec_from_file_location("terms", reader)
terms = importlib.util.module_from_spec(spec)
spec.loader.exec_module(terms)
sha = terms.digest


def now():
    return datetime.datetime.now(datetime.timezone.utc).isoformat()


def save(path, data):
    with path.open("x") as f:
        json.dump(data, f, sort_keys=True, indent=2)
        f.write("\n")


parser = argparse.ArgumentParser(description=__doc__)
for flag in ("kernel", "nanoda", "out"):
    parser.add_argument("--" + flag, type=Path, required=True)
args = parser.parse_args()
out = args.out.resolve()
assert out.is_relative_to(here.parents[1])
out.mkdir(parents=True)
arc = args.nanoda / "proof.ndjson.zst"
table = args.kernel / "declarations.tsv"
export = json.loads((args.nanoda / "export.end.json").read_text())
assert export["codes"] == [0, 0] and export["result_sha256"] == sha(arc)
assert "kernel_start empty=0 trust=0 " in (args.kernel / "native.log").read_text()
inputs = {str(p): sha(p) for p in (Path(__file__), reader, arc, table)}
rec = dict(id=uuid.uuid4().hex, purpose="Reconcile Lean inventory and exported stream",
           inputs=inputs, start=now(), cmd=sys.orig_argv, cwd=os.getcwd(),
           output=str(out), pid=os.getpid())
save(out / "start.json", rec)
print(rec["id"], rec["start"], flush=True)
kinds = dict(inductive="types", constructor="ctors", recursor="recs", theorem="thm",
             definition="def", opaque="opaque", quotient="quot", axiom="axiom")
with table.open() as f:
    rows = list(csv.DictReader(f, delimiter="\t", quoting=csv.QUOTE_NONE))
native = {row["name"]: kinds[row["kind"]] for row in rows}
assert len(native) == len(rows)
ds = terms.compute(arc)
actual = {name: info[0] for name, info in ds.items()}
save(out / "terms.json", ds)
missing = sorted(native.items() - actual.items())
extra = sorted(actual.items() - native.items())
rec.update(end=now(), count=len(ds), missing=missing, extra=extra, terms=sha(out / "terms.json"))
save(out / "end.json", rec)
assert native == actual, (missing[:5], extra[:5])
assert {name for name, kind in actual.items() if kind == "axiom"} == {"propext", "Classical.choice", "Quot.sound"}
assert all(sha(Path(p)) == h for p, h in inputs.items())
pred, root = ["OMA.S_oeis_a110464." + s for s in ("OddlyCA", "main")]
assert ds[pred][0] == "def" and ds[root][0] == "thm" and ds[root][2] and ds[pred][2]
save(out / "pass.json", dict(id=rec["id"], verdict="PASS", record=sha(out / "end.json"),
     count=len(ds), stream=sha(arc), inventory=sha(table), name_kinds=hashlib.sha256(terms.jbytes(actual)).hexdigest(),
     root_type=ds[root][1], predicate_body=ds[pred][2]))
print("PASS", len(ds), "declaration names and kinds")
