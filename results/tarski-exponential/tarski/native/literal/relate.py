"""Compare the native and original-import inventories.

This is a dependency and provenance diagnostic. Lean expression hashes
can collide. Use match.py for the actual type and prefix comparison.
"""
from collections import Counter
from hashlib import sha256
import gzip
import json
from pathlib import Path
import sys

ns = "TarskiExponentialFunctionProblem."
target = ns + "tarski_exponential_function_problem"
original = "FormalConjectures.Wikipedia.TarskiExponentialFunctionProblem"
common = {"FirstOrder.Language.Theory.IsDecidable", "FirstOrder.Language.Theory.IsRecursive",
          "FirstOrder.Language.orderedExpField", "OMA.solutionParser", "OMA.solutionSearch",
          "TarskiDC.no_escape", "TarskiDC.true_back", "TarskiDC.macintyre_wilkie",
          ns + "realSchanuel", ns + "RealSchanuelConjecture",
          "TarskiCross.from_source", "TarskiCross.source",
          "OAI.NumberTheory.Transcendence.schanuel"}
forbidden = {"sorryAx", "Lean.ofReduceBool", "TarskiScratch.eqProbe", "OMA.conditional",
             ns + "isDecidable_completeTheory_real_orderedField",
             ns + "isDecidable_completeTheory_realExp_of_realSchanuelConjecture"}


def require(c, msg):
    if not c:
        raise ValueError(msg)


def read(path, literal):
    rows = {}
    key = "OMA.solution" if literal else target
    blocked = forbidden | ({target} if literal else {"OMA.solution"})
    ax = set()
    remaining = common | {key}
    h = sha256()
    with (gzip.open if path.suffix == ".gz" else open)(path, "rb") as f:
        header = next(f)
        require(header == b"phase\tkind\tname\tmodule\tparent\ttype_hash\tbody_hash\tunsafe\tpartial\n",
                "unexpected table format")
        h.update(header)
        for raw in f:
            h.update(raw)
            phase, kind, name, mod, parent, ty, body, unsafe, partial = raw.decode().rstrip("\n").split("\t")
            require(unsafe == partial == "false" and name not in blocked, "excluded " + name)
            require(name not in rows, "duplicate " + name)
            require(kind not in ("theorem", "definition", "opaque") or body != "-", "missing " + name)
            if kind == "axiom":
                ax.add(name)
            if phase == "direct":
                remaining.discard(name)
            if name == key:
                require(kind == "theorem" and parent == "-" and
                        mod == ("Literal" if literal else "Full"), "root")
            if name == ns + "RealSchanuelConjecture":
                require(mod == (original if literal else "Frozen"), "Schanuel origin")
            rows[name] = (phase, kind, mod, ty, body)
    require(ax == {"Classical.choice", "propext", "Quot.sound"} and not remaining,
            "axioms or missing dependencies " + repr((ax, remaining)))
    counts = dict(Counter(row[0] for row in rows.values()))
    data = dict(root=key, count=len(rows), phases=counts, sha256=h.hexdigest(), axioms=sorted(ax))
    if literal:
        rows[target] = rows.pop(key)
    return rows, data


def differences(names):
    data = sorted(names)
    return dict(count=len(data), first=data[:20],
                sorted_names_sha256=sha256("".join(n + "\n" for n in data).encode()).hexdigest())


before, native = read(Path(sys.argv[1]), False)
after, literal = read(Path(sys.argv[2]), True)
require(native["sha256"] == "ba4dbc2db5246d26351442b3d1b20479435395a461e8f18cc3b830ca82323c9f",
        "wrong reference")
require(before[target][3] == after[target][3], "different root type hashes")
overlap = before.keys() & after.keys()
moves = Counter((before[n][2], after[n][2]) for n in overlap if before[n][2] != after[n][2])
report = dict(native=native, literal=literal, required_direct=sorted(common),
              aligned_root={"OMA.solution": target}, common_names=len(overlap),
              native_only=differences(before.keys() - after.keys()),
              literal_only=differences(after.keys() - before.keys()),
              changed_origins=[dict(previous=a, new=b, count=n) for (a, b), n in sorted(moves.items())],
              changed={label: differences(k for k in overlap if before[k][i] != after[k][i])
                       for i, label in enumerate(("phase", "kind", "origin", "type_hash", "body_hash"))})
print(json.dumps(report, indent=2, ensure_ascii=False))
