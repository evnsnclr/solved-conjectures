#!/bin/bash
# Materialize a detached version of the pinned statement in theorem-type position.
# Use the literal name of N here so the export comparison needs no aliases.
set -euo pipefail
umask 077
here=$(cd "$(dirname "$0")" && pwd -P)
input=$(cd "$(dirname "$1")" && pwd -P)/$(basename "$1")
mkdir "$2"
out=$(cd "$2" && pwd -P)
: "${ML_PATH:?Mathlib paths}" "${EXPORT:?absolute lean4export}"
export LEAN_PATH="$ML_PATH"
export LEAN_SYSROOT="$(lean --print-prefix)" LEAN_NUM_THREADS=1
cd "$out"
python3 -IB - "$here" "$input" <<'PY'
from pathlib import Path
import hashlib, sys
base = Path(sys.argv[1])
raw = Path(sys.argv[2]).read_bytes()
if hashlib.sha256(raw).hexdigest() != '31f2f791d8bf74a013543388b467a55bc44c9eeaa2fca4b90187b6eac9dd65d8':
    sys.exit('wrong LTS statement')
s = raw.decode()
ns = 'OMA.S_wp_szpiro_s_conjecture'
body = s[s.index('namespace '+ns):s.index(' := by\n  sorry')]
body = body.replace('theorem main : ', 'def target : Prop :=\n  ') + '\n\nend '+ns+'\n'
ref = (base/'Reference.lean').read_text()
if body != ref[ref.index('namespace SzpiroReference'):].replace('SzpiroReference', ns):
    sys.exit('different reference')
# The existing terms.py checker extracts the conclusion under two binders.
# T is used identically for the premise and conclusion of a tautology. No proof
# from this file is available to the candidate. Keep T in type position so the
# compiler does not hoist subproofs, as it can in a Prop-valued definition.
prefix, statement = body.split('def target : Prop :=\n  ')
t = statement.split('\n\nend '+ns)[0]
wrapper = f'theorem target (_ : True) (h : {t}) :\n    {t} := h\n\nend {ns}\n'
Path('Literal.lean').write_text('import Mathlib\n\n-- @LordMike, LTS, Apache 2.0. Identity test only.\n'+prefix+wrapper)

PY
lean -j1 -DautoImplicit=false -o Literal.olean Literal.lean
LEAN_PATH="$out:$ML_PATH" "$EXPORT" Literal -- OMA.S_wp_szpiro_s_conjecture.target 2>export.log |
  zstd -T1 -3 -q -o literal.ndjson.zst
test ! -s export.log
shasum -a 256 Literal.lean Literal.olean literal.ndjson.zst
