# Verifying Tarski’s exponential function problem

The [native theorem](tarski/native/lean/Full.lean) proves the [frozen statement](tarski/upstream/target.lean#L70-L77) with no hypotheses.

```lean
theorem TarskiExponentialFunctionProblem.tarski_exponential_function_problem :
    (FirstOrder.Language.orderedExpField.completeTheory ℝ).IsDecidable
```

Run these commands from `results/tarski-exponential` in Bash. Use fresh output directories and absolute paths. Once the dependencies below are installed, all checks run offline. Each command must succeed. The table links to recorded outputs.

| Proof | Lean | Nanoda | Constants |
|---|---|---|---:|
| Standalone 4.34.1 including auxiliary results | [Kernel](tarski/kernel34/evidence/kernel.txt) | [Transcript](tarski/root/evidence/printed.txt) | 184,556 |
| Native 4.33.1, single theorem | [Source replay](tarski/native/evidence/kernel.txt) and [export replay](tarski/kernel33/evidence/kernel.txt) | [Transcript](tarski/native/evidence/printed.txt) | 244,915 |
| 4.33.1 with the original FC import | [Kernel](tarski/native/literal/evidence/rebuild/kernel.txt) | [Transcript](tarski/native/literal/evidence/rebuild/nanoda.txt) | 244,917 |
| 4.33.1 program corollary | [Kernel](tarski/program/evidence/kernel.txt) | [Transcript](tarski/program/evidence/nanoda/printed.txt) | 244,925 |

Lean replays the dependencies from an empty environment at trust zero. Nanoda is an independent checker. The only axioms allowed are `propext`, `Classical.choice` and `Quot.sound`. The direct Lean export replays also check the three axiom types, reconstruct all proof records and compare the final theorem's arguments and actual proof applications.

## Inputs

Use a Unix system with Python 3.11+, Git, zstd, a C toolchain and symlink support. The direct 4.33.1 export replay also requires Python 3.14+ with `compression.zstd`. The recorded runs used macOS arm64. The alternate Unix linker path through `leanc` for the direct kernel checks is untested. Allow 5 GiB free for the standalone replay or 8 GiB for the native source run, plus installed dependencies and room for additional builds.

* Set `SOLUTION` to Andrew V. Sutherland’s [MIT Schanuel solution export](https://math.mit.edu/~drew/schanuel/exports/Schanuel.solution.ndjson.zst), compressed SHA-256 `2eccf6d224366d322ffcb03bbfa776bd79e32ce6251ffd00d975449414fb704a`. The checkers verify the terms locally. Attribution to [OpenAI’s proof](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1) uses the [MIT verification record](https://math.mit.edu/~drew/schanuel/index.html#Schanuel).
* Set `NANODA` to `target/release/nanoda_bin` built with `cargo build --release --locked --bin nanoda_bin` in [Nanoda 7aa17cf](https://github.com/ammkrn/nanoda_lib/tree/7aa17cf6d5aca6a298db935f5a317076db2d1e25).

```bash
set -euo pipefail
export SOLUTION NANODA
mkdir -p build
```

## Standalone replay on Lean 4.34.1

The first command needs neither Lean nor Mathlib. For the second, set `LEAN34` to the [4.34.1 installation directory](https://github.com/leanprover/lean4/tree/5045d0056413266e57c625dcd7c365b10e377c52) containing `bin/lean`. Both check the MIT stream followed by the included standalone extension.

```bash
python3 -IB tarski/root/replay.py "$SOLUTION" "$NANODA" build/nanoda34
python3 -IB tarski/kernel34/replay.py "$LEAN34" "$SOLUTION" build/kernel34
```

Combined uncompressed SHA-256 is `e6ebb0748c4568f94949433fc63b8a362b21dbc1e0b4087bb0279e4c30b8b6dd`. This checks the 4.34.1 proof object. The following builds address correspondence to the original 4.33.1 environment.

## Native source build on Lean 4.33.1

* Set `LEAN33` to the actual [4.33.1](https://github.com/leanprover/lean4/tree/819816b2e0a3bf405af45ae5c7af2491d8f5bee6) **executable** `bin/lean` with matching `leanc` and libraries.
* Set `FC` to a clean [Formal Conjectures checkout](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53). Each [manifest package](tarski/upstream/fc-manifest.json) must be checked out at its pinned revision in `$FC/.lake/packages/NAME` with its Lean libraries built under `.lake/build/lib/lean`. This includes Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.
* Set `EXPORT33` to a clean [lean4export checkout](https://github.com/leanprover/lean4export/tree/15f6055e299ad5b89345e533cc2192f4cc00f659).

```bash
export FC LEAN33 EXPORT33
python3 -IB tarski/replay33.py build/full33 --solution "$SOLUTION" --all --nanoda
F="$PWD/build/full33"
P="$F/proof.ndjson.zst"
grep -F 'audit_success target=TarskiExponentialFunctionProblem.tarski_exponential_function_problem' "$F/kernel.log"
cmp "$F/TargetCheck.log" tarski/native/evidence/target-check.txt
cmp "$F/nanoda.log" tarski/native/evidence/printed.txt
```

This builds the local Lean sources using the pinned packages and the MIT terms plus the included arithmetic extension. It checks the [arithmetic transfer](tarski/native/lean/RawBack.lean), replays the closure and produces `$P` with decoded SHA-256 `88cec761e1e4c96f4685390318a261a48131ff28ced4ed1667fbb87e351181dc`. Keep this build for the next checks.

For an additional direct kernel replay of the export, the runner requires the exact compressed bytes from zstd 1.5.7, SHA-256 `18f4edc597bf49505bcf8c6159c9947e313f49b5a907cb3ffb4a4dde0469b307`. A different compressor can change the archive digest.

```bash
python3 -IB tarski/kernel33/replay.py "$LEAN33" "$P" build/kernel33
```

## Comparison with the unmodified FC import

The following builds 282 original FC modules and exports the target type and its dependencies. [Literal.lean](tarski/native/literal/Literal.lean) takes the original theorem’s type for `OMA.solution`. It shares four arithmetic objects with the native build. The closure audit excludes all three admitted theorems from the original target file.

```bash
D=tarski/native/literal
python3 -IB "$D/original.py" build --fc "$FC" --lean "$LEAN33" --out build/upstream
python3 -IB "$D/original.py" compare --fc "$FC" --lean "$LEAN33" --out build/upstream
python3 -IB "$D/project.py" --upstream build/upstream build/projection
python3 -IB "$D/match.py" build/projection "$P" build/projection/native.json
python3 -IB "$D/literal.py" --native "$F" --upstream build/upstream --nanoda build/literal
cmp build/literal/jobs/runs/nanoda/*/log "$D/evidence/rebuild/nanoda.txt"
python3 -IB "$D/match.py" --literal build/projection build/literal/proof.ndjson.zst build/projection/literal.json
python3 -IB "$D/relate.py" "$F/audit/declarations.tsv" build/literal/audit/declarations.tsv
```

Both comparisons require the same resolved target and the exact FC dependency prefix of 50,564,559 bytes. The original-import proof adds two integer-order definitions. Its decoded SHA-256 is `2aedaec1078e3b162758e667deb380e81034f764a5a85781f1d25776c9530a31`. The inventory comparison uses short expression hashes as diagnostics. A successful local import does not establish acceptance under a one-file submission rule.

## Total program corollary

[Program.lean](tarski/program/Program.lean) proves existence of a single code that halts on every natural number and rejects false sentences and invalid encodings. No executable was extracted. The commands recompile the source, replay it, compare its exported extension to the included bytes and check the joint stream with Nanoda.

```bash
U="$PWD/build/program"
mkdir "$U"
mkdir "$U/audit"
export LEAN_SYSROOT="$(dirname "$(dirname "$LEAN33")")"
export LEAN_PATH="$U:$F/src"
for pkg in $(python3 -IB -c 'import json; print(*(p["name"] for p in json.load(open("tarski/upstream/fc-manifest.json"))["packages"]))'); do
  export LEAN_PATH="$LEAN_PATH:$FC/.lake/packages/$pkg/.lake/build/lib/lean"
done
"$LEAN33" -j2 -DautoImplicit=false -R tarski/program -o "$U/Program.olean" tarski/program/Program.lean
"$LEAN33" -j2 --run "$F/Replay33.lean" Program TarskiExponentialFunctionProblem.exists_total_program inspect "$U/audit"
python3 -IB tarski/program/compare.py "$F/audit/declarations.tsv" "$U/audit/declarations.tsv"
python3 -IB tarski/native/archive.py export "$U/both.ndjson.zst" \
  "$LEAN33" -j2 --run "$EXPORT33/Main.lean" Program -- \
  TarskiExponentialFunctionProblem.tarski_exponential_function_problem \
  TarskiExponentialFunctionProblem.exists_total_program
python3 -IB tarski/program/split.py "$P" "$U/both.ndjson.zst" "$U/split"
zstd -dcq "$U/split/program-extension.ndjson.zst" > "$U/extension.ndjson"
zstd -dcq tarski/program/program-extension.ndjson.zst | cmp - "$U/extension.ndjson"
python3 -IB tarski/program/replay.py "$P" "$NANODA" build/nanoda-program
cmp build/nanoda-program/printed.txt tarski/program/evidence/nanoda/printed.txt
```

The joint decoded SHA-256 is `0136c897514d5243cc989f6b427e79e60677102b25225cf353b3f6df589d29b9`.

## Rebuild the standalone extension from source

Use a separate shell with Lean 4.34.1 on `PATH` and the matching Mathlib at [d13f23b](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612). Set `LEAN_PATH` to its compiled libraries and dependencies, `LEAN4EXPORT` to the [076e8e5 exporter](https://github.com/leanprover/lean4export/tree/076e8e57707e813375e8f9da8bf989799ace9680) compiled for this Lean, and `SOLUTION` as above. Use fresh output paths with space for several uncompressed proof streams.

```bash
set -euo pipefail
mkdir -p build
python3 -IB tarski/replay33.py build/prepared --prepare-only
python3 -IB tarski/formal/compile.py build/prepared/src "$LEAN4EXPORT" build/base
python3 -IB tarski/root/compile_root.py build/prepared/src build/base "$LEAN4EXPORT" build/full
zstd -dq "$SOLUTION" -o build/mit.ndjson
python3 -IB tarski/root/owned.py build/full/origins.ndjson build/mit.ndjson build/full/local.ndjson build/isolated.ndjson build/renamed.json
python3 -IB tarski/formal/scan.py build/mit.ndjson build/isolated.ndjson build/index.json
python3 -IB tarski/root/join_root.py tarski/formal build/mit.ndjson build/isolated.ndjson build/index.json build/extension.ndjson build/merge.json
cmp tarski/root/evidence/merge.json build/merge.json
zstd -dcq tarski/root/root-extension.ndjson.zst | cmp - build/extension.ndjson
python3 -IB tarski/root/inspect_root.py build/mit.ndjson build/extension.ndjson | cmp - tarski/root/evidence/inspected.json
```

The [base manifest](tarski/formal/lean-sources.json) binds the first 15 modules. The [port manifest](tarski/root/sources.json) records the source and final hashes of 145 additional modules, including import changes and the proof adjustment in `SignedCover`. The last comparisons check the merge record, uncompressed extension and theorem application. Use the standalone replay above to check the proof terms.
