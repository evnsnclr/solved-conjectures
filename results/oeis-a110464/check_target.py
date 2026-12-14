"""Compare the pinned OMA file with the proof and separately expanded reference.

This is a text check. For Lean's definitional equality and direct assignment,
build lean/Compare.lean. No upstream placeholder is ever imported.
"""
import argparse
import hashlib
import json
from pathlib import Path
import re

if not __debug__:
    raise SystemExit("Assertions required")
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("statement", type=Path, help="Pinned upstream statements/oeis-a110464.lean")
args = parser.parse_args()
here = Path(__file__).resolve().parent
pin = json.loads((here / "evidence/target.json").read_text())
data = args.statement.read_bytes()
assert hashlib.sha256(data).hexdigest() == pin["statement_sha256"]
assert hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest() == pin["statement_blob"]
ref = (here / "lean/Reference.lean").read_bytes()
assert hashlib.sha256(ref).hexdigest() == pin["reference_sha256"]


def between(s, start, end):
    assert s.count(start) == 1
    return s.split(start, 1)[1].split(end, 1)[0].strip()


def compact(s):
    return " ".join(s.split())


def renamed(s, names):
    return re.sub(r"[\w']+", lambda m: names.get(m[0], m[0]), s)


raw = data.decode()
pred_start = "def OddlyCA (m : ℕ) : Prop :="
thm_start = "theorem main :"
predicate = between(raw, pred_start, thm_start)
statement = between(raw, thm_start, ":= by")
definition = (here / "lean/Definition.lean").read_text()
proof = (here / "lean/OddCA.lean").read_text()
assert predicate == between(definition, pred_start, "end OMA.S_oeis_a110464")
assert statement == between(proof, thm_start, ":= by")
print("Exact predicate and root signature match the pinned OMA file.")

# The formal verification specialist wrote the expansion check independently
# of both the reference author and the lead's solution.
expanded = renamed(compact(statement), {"m": "a", "m'": "b", "j": "c"}).replace("p.Prime", "Nat.Prime p")
for candidate, exponent in zip("abc", "xyz"):
    key = "OddlyCA " + candidate
    assert expanded.count(key) == 1
    body = renamed(compact(predicate), {"m": candidate, "ε": exponent})
    expanded = expanded.replace(key, "(" + body + ")")
assert expanded == compact(between(ref.decode(), "def Reference : Prop :=", "end Independent110464"))
print("All three expansions match the independently authored reference after binder renaming.")
