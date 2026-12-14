# Replaying the disproof of MO 21003

Run from the root of this checkout. The complete build uses `--curves` and the complete audit uses `--root`. The driver requires these selectors for the proof. Use this path for Lean 4.34.1.

## Inputs

Use a fresh shell, Python 3.11+ with assertions enabled, Git, curl, Ninja and zstd. The recorded host used arm64 macOS, Python 3.14.3 and zstd 1.5.7. Set the following variables to absolute paths. Prepare the pinned tools and external inputs in separate directories. Build products in this checkout belong under ignored `build/`.

| Variable | Required content |
|---|---|
| `LEAN` | `bin/lean` from [Lean 4.34.1](https://github.com/leanprover/lean4/tree/5045d0056413266e57c625dcd7c365b10e377c52) |
| `ML` | [Mathlib d13f23b](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612) with its locked dependencies. Set this only if skipping the source rebuild below |
| `OPENAI_LEAN` | The [lean directory](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean) at OpenAI/math `0a7d702ba75db81ba09de7600adeefcd637588c1`. [Manifest](openai.json) for the 1,266 files under Vojta.Main and [two sampling file hashes](Interfaces.md) |
| `RR_LEAN` | The root of [Guanghao Li's repository](https://github.com/vaca22/riemann-roch-function-fields/tree/dbca5beed1da77e2ecd1eec207d0451fa57e8aa6). [port.py](curve/port.py) verifies [both sets of hashes](curve/rr.json) and applies [the patch](curve/rr.patch) to temporary copies of 16 files |
| `FROZEN_TARGET` | The exact bytes of [statements/mo-21003.lean](https://raw.githubusercontent.com/lefttosolve2/open-math-agents/c0427ab22adfdb6a0f73c7d5bbd171f68dc743b8/statements/mo-21003.lean), SHA-256 `a423fd33239a2c062f9d126c41ece33248107613269b969f4c8f2c1ff9180c3e` |
| `EXPORTER` | [lean4export 076e8e5](https://github.com/leanprover/lean4export/tree/076e8e57707e813375e8f9da8bf989799ace9680), compiled against **4.34.1**. Use `lake +leanprover/lean4:v4.34.1 build lean4export` in that checkout and select `.lake/build/bin/lean4export` |
| `NANODA` | [Nanoda 7aa17cf](https://github.com/ammkrn/nanoda_lib/tree/7aa17cf6d5aca6a298db935f5a317076db2d1e25), built with `cargo build --locked --release --bin nanoda_bin`. Select `target/release/nanoda_bin` |

The recorded Mathlib `lake-manifest.json` has SHA-256 `8f67b2cf24143ac091cdb425e886c2164b2fc2d6fbccd6db9454b697f9541a67`. See the [collection tool recipes](../../results/erdos-ulam/VERIFY.md#replay-from-source) for the exporter and Rust builds used for the existing binaries. The [receipt](evidence/receipt.json) records the executables by digest. Check compiler version as well as the launcher digest.

## Rebuild the Lean dependencies

Use a repository path without spaces and an empty build directory. The compiler and its standard library, Python, Ninja, curl, Git, lean4export, zstd and Nanoda are trusted tools. This procedure rebuilds the Lean project dependencies including Mathlib from the specified upstream sources. It does not bootstrap the toolchain. A build can take several hours and needs space for the sources, objects, traces and proof exports. Allow at least 12 GiB of free disk beyond the tools and external inputs. Set LEAN to the executable inside the distribution.

```sh
set -eu
R=results/mo-21003
export LEAN
export LEAN_SYSROOT=$(dirname "$(dirname "$LEAN")")
mkdir -p build
df -h .
uptime
python3 -IB "$R/clean/run.py" build/cleanSources "Fetch pinned Lean package sources" python3 -IB "$R/clean/fetch.py"
python3 -IB "$R/clean/run.py" build/cleanML02 "Rebuild Mathlib from source" python3 -IB "$R/clean/mathlib.py" 9
export LEAN_PATH="$PWD/build/cleanML/lib"
```

The downloader gets the pinned Mathlib source archive and verifies the manifest hash before fetching the listed package revisions. Compare the archives with [these recorded hashes](evidence/packages.txt). The compiler search path contains the new objects and the toolchain only. The Ninja file describes the actual graph. The logs and manifests stay under build. The final argument limits concurrent Lean processes and may be reduced. In the recorded run the first graph mistook an example in a documentation comment for an import and stopped before compilation. The corrected graph used a fresh output directory.

## Build the proof and run both kernels

Check free space, load and existing jobs before launch. The build can take substantial time. Use a fresh, empty run directory and keep it for inspection. The following commands have no parent build or OpenAI object cache. Each module is scheduled once its project imports are available. Build and replay plans, starts, logs, output digests and ends stay in the named directories.

```sh
set -eu
R=results/mo-21003
mkdir -p build
D=$(mktemp -d "$PWD/build/replay.XXXXXXXX")
export LEAN ML OPENAI_LEAN RR_LEAN FROZEN_TARGET EXPORTER NANODA
export TMPDIR="$D" LEAN_NUM_THREADS=1
unset OAI_OBJECTS
set_mo21003_packages() {
    LEAN_SYSROOT=$(dirname "$(dirname "$LEAN")")
    LEAN_PATH="$1/.lake/build/lib/lean"
    for pkg in "$1"/.lake/packages/*; do
        if test -d "$pkg/.lake/build/lib/lean"; then
            LEAN_PATH="$LEAN_PATH:$pkg/.lake/build/lib/lean"
        fi
    done
    export LEAN_SYSROOT LEAN_PATH
}
if test -f "$PWD/build/cleanML/lib/Mathlib.olean"; then
    export LEAN_PATH="$PWD/build/cleanML/lib"
else
    set_mo21003_packages "$ML"
fi
"$LEAN" --version
df -h .
uptime
python3 -IB "$R/build.py" --curves --jobs 2 "$D/full"
python3 -IB "$R/build.py" --inspect "$D/full"
python3 -IB "$R/verify.py" kernel --root "$D/full" "$D/k"
python3 -IB "$R/verify.py" export --root "$D/full" "$D/proof"
python3 -IB "$R/verify.py" nanoda --root "$D/proof" "$D/n"
python3 -IB "$R/verify.py" reference "$D/full" "$D/ref"
python3 -IB "$R/verify.py" nanoda-ref "$D/ref" "$D/rn"
python3 -IB "$R/verify.py" compare --root "$D/k" "$D/proof" "$D/ref" "$D/c"
python3 -IB "$R/verify.py" inspect "$D/k" "$D/proof" "$D/n" "$D/ref" "$D/rn" "$D/c"
cat "$D/full/records/ExactRoot.log" "$D/k/kernel.log" "$D/n/checker.log" "$D/c/comparison.json"
```

### What each check establishes

1. The local [build adapter](build.py) reuses the collection's [Erdős–Ulam scheduler](../../results/erdos-ulam/build.py). The single admitted theorem body in the **hash-pinned question** is expected to give a warning. No proof module gets this exception. [NoPairing](curve/NoPairing.lean) proves the literal negation before importing that question. [ExactRoot](curve/ExactRoot.lean) assigns it to the negation of `type_of% @OMA.S_mo_21003.main`. The [printed axioms](evidence/axioms.txt) cover both roots and the adjoint construction.
2. [DependencyReplay](../../scripts/DependencyReplay.lean) follows types and values, adds inductive, constructor, recursor and quotient support, and checks origins, unsafe or partial dependencies and foundation declarations. It runs a new empty Lean kernel with trust level zero. [verify.py](verify.py) checks the exact inventory against required lemmas and excludes the admitted source, `sorryAx`, `Lean.ofReduceBool` and the earlier conditional wrappers. Propositions such as `RemainingGeometry` are definitions used in the derivation. Their proofs appear in the root term. Look for `kernel_success` with zero generated extras and `audit_success target=OMA.disproof`.
3. [Nanoda](../../results/erdos-ulam/certificate.py) checks the separately exported proof and reference streams with [the three-axiom policy](../../scripts/config.json). Underscores in the pretty print suppress proof bodies. The checker reads those bodies. Both receipts use the field `kind=proof` because the same strict routine is called with a separate list of reference names.
4. [Reference](Reference.lean) imports Mathlib alone. Its definitions express the requested negation, the positive existence statement and a negation changing bijective to injective. The [term fingerprint code](../../scripts/terms.py) in the full-root path runs unchanged, with no aliases. It ignores binder names and binder hints. It compares declaration data across both exports and compares the **entire type** of both proof roots to the body of `expected`. It requires three distinct control fingerprints. The exported proof declaration names and kinds must also agree with the Lean inventory. The [recorded comparison](evidence/comparison.json) removes zero hypotheses.

## Recorded dependency build

The [source build record](evidence/mathlib.json) identifies 8,530 Mathlib modules and 378 supporting modules. We checked all 44,540 generated files by SHA-256 before launching the proof build. Its sole external library directory contained these fresh objects. The record includes the hashes of the two generated inventories, `sources.json` and `objects.json`, and the Mathlib object used by the proof build. The [package list](evidence/packages.txt) records the downloaded archives. Generated object bytes can depend on paths and the platform.

Run `python3 -IB results/mo-21003/check_receipt.py` to check the [manifest](SHA256SUMS), source hashes, declaration counts, control comparisons and selected log markers. This checks consistency within this checkout. Replaying the proof requires the commands above.
