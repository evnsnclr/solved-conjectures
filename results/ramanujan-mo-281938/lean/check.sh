#!/bin/sh
# From the source bundle, in a Lean 4.34.1 environment with pinned Mathlib.
# The second option may name an existing output of rebuild.py. No network access needed.
set -eu
umask 077
cd "$(dirname "$0")"
test $# -ge 1 && test $# -le 2 || { echo 'usage: sh check.sh NEW_OUTPUT [EXISTING_OAI_OBJECTS]' >&2; exit 2; }
: "${LEAN_PATH:?set LEAN_PATH to Mathlib and its pinned dependencies only}"
lean --version | grep 5045d0056413266e57c625dcd7c365b10e377c52
mkdir "$1"
out=$(cd "$1" && pwd -P)
if [ $# = 1 ]; then
  python3 -IB rebuild.py --out "$out/oai" --workers "${WORKERS:-2}" --reserve-gb "${RESERVE_GB:-4}"
  oai="$out/oai"
else
  oai=$(cd "$2" && pwd -P)
fi
test -f "$oai/OAI/NumberTheory/Transcendence/MixedTate/Four.olean"
mkdir -p "$out/objects/MO" "$out/objects/AE" "$out/main" "$out/structural"
export LEAN_PATH="$out/objects:$oai:$LEAN_PATH"
for m in MO/Definitions MO/R1 MO/H1 MO/H2 AE/Reduction AE/Original AE/JointFour AE/FourExponentials AE/H1 AlaogluErdos MO/H3 RamanujanMO Reference CheckRoot Obstruction
do
  printf 'Compiling %s\n' "$m"
  lean -j2 -DautoImplicit=false -o "$out/objects/$m.olean" "$m.lean"
done
lean -j2 --run Replay.lean RamanujanMO OMA.S_mo_281938.main final "$out/main"
lean -j2 --run StructuralReplay.lean Obstruction MOObstruction.ratio_iff_noDouble final "$out/structural"
printf 'Finished both kernel replays in %s\n' "$out"
