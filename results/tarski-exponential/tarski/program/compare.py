"""Compare Lean's inventories for the original theorem and program corollary.

The inventory stores short, non-cryptographic expression hashes. This is a
check of the extra dependencies, independent of the actual kernel replay.
"""
from collections import Counter
import gzip
import hashlib
import json
from pathlib import Path
import sys


def require(ok, message):
    if not ok:
        raise ValueError(message)


def inspect(path, old):
    open_file = gzip.open if path.suffix == ".gz" else open
    h = hashlib.sha256()
    extras = []
    rows = {}
    phases = Counter()
    axioms = set()
    relevant = set()
    with open_file(path, "rb") as f:
        header = next(f)
        h.update(header)
        require(header == b"phase\tkind\tname\tmodule\tparent\ttype_hash\tbody_hash\tunsafe\tpartial\n",
                "wrong header")
        for raw in f:
            h.update(raw)
            phase, kind, name, module, _, ty, body, unsafe, partial = raw.decode().rstrip("\n").split("\t")
            require(name not in rows, "duplicate " + name)
            require(unsafe == partial == "false", "unsafe or partial " + name)
            require(kind not in ("definition", "opaque", "theorem") or body != "-",
                    "missing body " + name)
            require(name not in ("sorryAx", "Lean.ofReduceBool", "TarskiScratch.eqProbe"),
                    "unexpected dependency " + name)
            rows[name] = (kind, module, ty, body)
            if kind == "axiom":
                axioms.add(name)
            phases[phase] += 1
            if phase == "direct" and name in needed:
                relevant.add(name)
            if old is not None:
                if name in old:
                    require(rows[name] == old.pop(name), "changed inventory data " + name)
                else:
                    extras.append(dict(name=name, kind=kind, module=module, phase=phase,
                                       type_hash=ty, body_hash=body))
    require(axioms == {"propext", "Quot.sound", "Classical.choice"}, "axiom set")
    if old is not None:
        require(not old, "missing old declaration")
        require(relevant == needed, "missing direct dependency " + repr(needed - relevant))
    return rows, dict(tsv_sha256=h.hexdigest(), count=len(rows), phases=phases,
                      axioms=sorted(axioms), additional=extras)


ns = "TarskiExponentialFunctionProblem."
needed = {ns + "tarski_exponential_function_problem", ns + "TrueCode", ns + "exists_total_program",
          "Nat.Partrec.Code.eval", "Nat.Partrec.Code.exists_code", "OMA.solutionParser",
          "TarskiDC.macintyre_wilkie", "TarskiDC.no_escape", "TarskiDC.true_back"}
base, extended = map(Path, sys.argv[1:])
old, before = inspect(base, None)
require(before["count"] == 244915, "native count")
_, after = inspect(extended, old)
require(after["count"] == 244925 and len(after["additional"]) == 10, "program count")
print(json.dumps(dict(native=before, program=after, required_direct=sorted(needed)), indent=2))
