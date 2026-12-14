"""Compare the FC type and its declaration closure with a 4.33.1 proof.

Use after project.py. This checks statement correspondence, not typing. An
empty kernel and Nanoda must separately accept the matched proof digest.
"""
from argparse import ArgumentParser
from array import array
from collections import Counter
import hashlib
import json
from pathlib import Path
import subprocess

p = ArgumentParser(description=__doc__)
p.add_argument("projection", type=Path)
p.add_argument("proof", type=Path)
p.add_argument("output", type=Path)
p.add_argument("--literal", action="store_true", help="compare the OMA.solution export")
a = p.parse_args()
target = ("OMA.solution" if a.literal else
          "TarskiExponentialFunctionProblem.tarski_exponential_function_problem")
ins = json.loads((a.projection / "projection.json").read_bytes())
typ = a.projection / ins["projection"]
decode = json.JSONDecoder().decode


def check(test, msg):
    if not test:
        raise ValueError(msg)


def sha(f):
    with f.open("rb") as b:
        return hashlib.file_digest(b, "sha256").hexdigest()


# Type arguments in this particular goal are all applications or constants
# with zero universe levels. Reject every other shape on the reached paths.
class Tree:
    def __init__(self):
        self.first = array("I")
        self.second = array("I")
        self.tag = bytearray()

    def add(self, r):
        i = r["ie"]
        check(i == len(self.tag), "expression index")
        k = x = y = 0
        if "app" in r:
            k = 1
            x, y = r["app"]["fn"], r["app"]["arg"]
            check(max(x, y) < i, "forward edge")
        elif "const" in r and not any(r["const"]["us"]):
            k = 2
            x, y = r["const"]["name"], len(r["const"]["us"])
        self.first.append(x)
        self.second.append(y)
        self.tag.append(k)

    def expression(self, i):
        k, x, y = self.tag[i], self.first[i], self.second[i]
        if k == 1:
            return [self.expression(x), self.expression(y)]
        check(k == 2 and x in constants, "type refers outside FC dependency prefix")
        return dict(index=x, name=name(x), levels=[0] * y)

    def trim(self, n):
        del self.tag[n:]
        del self.first[n:]
        del self.second[n:]


# Keep name components separate so that a component containing a dot or a
# number can never be mistaken for the same-looking hierarchical name.
names = [None]
parents = array("I", [0])
constants = set()
kinds = Counter()
axioms = []
tree = Tree()


def name(n):
    parts = []
    while n:
        parts.append(names[n])
        n = parents[n]
    return list(reversed(parts))


def record(r, prefix):
    if "ie" in r:
        tree.add(r)
    elif "in" in r:
        n = r["in"]
        v = r.get("str", r.get("num"))
        check(v["pre"] < n == len(names), "name index")
        parents.append(v["pre"])
        names.append(v.get("str", v.get("i")))
    elif "il" not in r and "meta" not in r and prefix:
        [(tag, body)] = r.items()
        if tag == "inductive":
            group = [(kind, d) for kind in ("types", "ctors", "recs") for d in body[kind]]
        else:
            check(tag in ("def", "quot", "opaque", "axiom", "thm"), "record kind")
            group = [(tag, body)]
        for kind, d in group:
            n = d["name"]
            check(n not in constants and n < len(names), "declaration index")
            constants.add(n)
            kinds[kind] += 1
            if kind == "axiom":
                axioms.append(name(n))


check(ins["original"] == "cee8fb2a2eca8d675d78c2735529904ca56a29f6c8ae0bda374db71a0ae808a3",
      "changed FC source")
check(sha(typ) == ins["projection_sha256"], "changed statement export")
h, proof = hashlib.sha256(), hashlib.sha256()
size = 0
with typ.open("rb") as statement, subprocess.Popen(
        ["zstd", "-dcq", a.proof], stdout=subprocess.PIPE) as proc, proc.stdout as cert:
    for raw in statement:
        r = decode(raw.decode())
        if r == {"statementStart": True}:
            break
        if cert.readline() != raw:
            raise ValueError("prefix mismatch at byte " + str(size))
        size += len(raw)
        h.update(raw)
        proof.update(raw)
        record(r, True)
    else:
        raise ValueError("missing statement marker")
    check(sorted(axioms) == [["Classical", "choice"], ["Quot", "sound"], ["propext"]],
          "axioms in statement prefix")
    length = len(tree.tag)
    for raw in statement:
        r = decode(raw.decode())
        if "statementType" in r:
            check(not statement.read(1) and r["statementType"] == ins["type_index"], "type index")
            expected = tree.expression(r["statementType"])
            break
        check("ie" in r, "unexpected dependency after statement prefix")
        tree.add(r)
    else:
        raise ValueError("missing FC type index")
    tree.trim(length)
    print("matched FC dependency bytes", size, "declarations", len(constants), flush=True)
    for raw in cert:
        proof.update(raw)
        r = decode(raw.decode())
        record(r, False)
    check(proc.wait() == 0, "decompression")
    thm = r["thm"]
    check(name(thm["name"]) == target.split(".") and thm["levelParams"] == [] and
          thm["all"] == [thm["name"]] and "value" in thm, "unexpected last declaration")
    check(tree.expression(thm["type"]) == expected, "different root type")
if not a.literal:
    check(proof.hexdigest() == "88cec761e1e4c96f4685390318a261a48131ff28ced4ed1667fbb87e351181dc",
          "unexpected native proof")
res = dict(root=target, verified_against=ins["original"],
           projection_sha256=ins["projection_sha256"], proof_sha256=proof.hexdigest(),
           prefix_sha256=h.hexdigest(), prefix_bytes=size, prefix_declarations=len(constants),
           prefix_kinds=kinds, prefix_axioms=axioms, prefix_expressions=length,
           fc_type_index=ins["type_index"], proof_type_index=thm["type"], equal=True,
           expression=expected)
with a.output.open("x") as f:
    json.dump(res, f, indent=2, ensure_ascii=False)
    f.write("\n")
print(target, "identical statement and dependency prefix", proof.hexdigest())
