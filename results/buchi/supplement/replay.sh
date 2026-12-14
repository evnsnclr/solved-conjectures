#!/bin/sh
# Run from the repository root. LEAN_PATH should contain Mathlib and its packages.
# Arguments are the output from verify.py, then a fresh directory.
set -eu
umask 077
test "$#" -eq 2
base=$(cd "$1" && pwd)
root=$(pwd)
mkdir "$2"
out=$(cd "$2" && pwd)
mkdir "$out/tmp" "$out/home" "$out/replay"
export HOME="$out/home" TMPDIR="$out/tmp" XDG_CACHE_HOME="$out/home/.cache"
export LEAN_PATH="$out:$base/objects:$LEAN_PATH" LEAN_NUM_THREADS=2
check=scripts/DependencyReplay.lean
target=Buchi.Pasten.from_pasten
{
    echo "id=$(basename "$out") input=$(basename "$base") purpose=conditional-transfer"
    date -u '+start=%Y-%m-%dT%H:%M:%SZ'
    lean --version
    shasum -a 256 results/buchi/supplement/*.lean results/buchi/supplement/replay.sh "$check"
    (cd "$base/objects" && shasum -a 256 BuchiFinish.olean)
    cd "$root/results/buchi/supplement"
    for module in PastenSpecialization Transfer; do
        lean -j2 -DautoImplicit=false -DwarningAsError=true -o "$out/$module.olean" "$module.lean"
        (cd "$out" && shasum -a 256 "$module.olean")
    done
    lean -j2 --run "$root/$check" Transfer "$target" no-forms "$out/replay" > "$out/kernel.log"
    grep -F "audit_success target=$target mode=no-forms" "$out/kernel.log" >/dev/null
    tail -n +2 "$out/kernel.log"
    cd "$out"
    for thm in Buchi.Pasten.finite_B27_of_finite_rationalQuadratics Buchi.Pasten.finite_B27_of_finite_integerQuadratics Buchi.of_finite_B27; do
        grep -F "$(printf 'direct\ttheorem\t%s\t' "$thm")" replay/declarations.tsv >/dev/null
        echo "direct=$thm"
    done
    shasum -a 256 kernel.log replay/*.tsv
    date -u '+success=%Y-%m-%dT%H:%M:%SZ'
} > "$out/receipt.txt" 2>&1
cat "$out/receipt.txt"
