# Verifying the Erdős–Ulam theorem

[Proof](PROOF.md) · [Source and credits](SOURCES.md) · [Review](REVIEW.md) · [Machine record](evidence/receipt.json)

From the collection root, with Python 3.11 or newer, run the inexpensive integrity check.

```sh
python3 -IB results/erdos-ulam/verify.py
```

This checks the recorded results, file hashes, two effective source inventories, statement controls and selected shared files. A proof replay requires the [build and checker steps](#replay-from-source) below.

## What passed on 14 December 2026

| Check | Direct import | Standalone |
| --- | ---: | ---: |
| Source | [Official.lean](lean/Official.lean) | [Standalone.lean](lean/Standalone.lean) |
| Compiler | [Lean 4.33.1](https://github.com/leanprover/lean4/tree/819816b2e0a3bf405af45ae5c7af2491d8f5bee6) | [Lean 4.34.1](https://github.com/leanprover/lean4/tree/5045d0056413266e57c625dcd7c365b10e377c52) |
| Mathlib | [0df444a](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) | [d13f23b](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612) |
| Axioms in conclusion | [3](evidence/4.33.1/axioms.txt) | [3](evidence/4.34.1/axioms.txt) |
| Through types and values | 103,835 | 104,182 |
| Structural support | 1,193 | 1,191 |
| Fresh Lean kernel | [105,028](evidence/4.33.1/lean.txt) | [105,373](evidence/4.34.1/lean.txt) |
| Nanoda proof | [105,028](evidence/4.33.1/nanoda.txt) | [105,373](evidence/4.34.1/nanoda.txt) |
| Nanoda reference | [16,731](evidence/4.33.1/reference.txt) | [16,775](evidence/4.34.1/reference.txt) |
| Matching shared declarations | [16,727](evidence/4.33.1/comparison.json) | [16,771](evidence/4.34.1/comparison.json) |
| Different shared declarations | 0 | 0 |
| Origin modules, of which OpenAI | 3,278 / 567 | 3,315 / 567 |

1. **Exact target.** [The original source](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/Wikipedia/ErdosUlamProblem.lean#L44-L58) asks whether a set exists. `Official` imports that module and queries its theorem's type. The module contains three admitted theorem bodies. The only declaration from Formal Conjectures in the entire dependency inventory of `OMA.disproof` is `ErdosUlamProblem.PairwiseRationalDistances`. No admitted proof or `sorryAx` is reachable. `Standalone` uses a literal copy of the definition and negates the same proposition.
2. **Lean replay.** [The driver](../../scripts/DependencyReplay.lean) and its [4.33.1 adaptation](lean/Replay33.lean) trace the actual theorem and its dependencies, including theorem bodies, inductive families, constructors, recursors and quotient support. They check origins and foundation axioms against Init, reject unsafe or partial dependencies, replay from an empty kernel at trust level zero and compare the resulting declarations. Both runs reached `LinearForms.uniformFormsBound` and `exists_belyi` through types and values. Each generated zero extras. The only axioms were `propext`, `Classical.choice` and `Quot.sound`.
3. **Second kernel.** We exported the proof and, separately, a [Mathlib-only reference](lean/Reference.lean) using lean4export. The Rust checker Nanoda checked all four streams with [the three-axiom allowlist](../../scripts/config.json). The printed underscores hide checked proof bodies. [The comparison](certificate.py) matched every exported proof declaration's name and kind to the corresponding Lean inventory.
4. **Statement controls.** [The fingerprint algorithm](../../scripts/terms.py) compares each common declaration's kind, type, value and auxiliary data. It omits binder names and binder hints. For 4.33.1 we changed only the version guard. In each build the type of `OMA.disproof` matched the body of `expected`. The underlying plane theorem matched `expanded`, which unfolds the distance predicate. The four reference bodies have distinct fingerprints. `opposite` asserts existence and `squared` changes only the exponent in the expanded form. The rational grid refutes the squared-distance control. Both builds give the same target type fingerprint, `f4cc19dc44862db9adb4926c38582b9c5ec6f7f0924462862c4e7277cf66cb90`.

## Source versions and compatibility

The [two](../../lean/closure.json) [inventories](lean/extra.json) pin 646 + 13 original OpenAI files to [0a7d702](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1). [build.py](build.py) verifies the Git blobs, SHA-256 digests and import lists before writing separate source copies. It adds `Ulam`, one theorem wrapper and `Reference`. Each build has 662 sources.

* **4.34.1.** The OpenAI sources are unchanged. We used existing dependency objects and compiled the three local modules. Of the 567 OpenAI modules in the proof, 555 came from a previously checked build and 12 from local dependency builds. The [review](REVIEW.md) covered the origin records. The commands below give a clean build without that cache.
* **4.33.1.** The [literal transformations](lean/backport.json) adapt 204 OpenAI modules and `Ulam` to the older API. They cover import paths, names, proof steps, inference and the older Mathlib definition of `MvPolynomial.coeff`. A derivation name changes in a sheaf definition outside the proof dependencies. The original target, wrapper and selected arithmetic statements in [SOURCES.md](SOURCES.md) are unchanged. Both versions typecheck independently. Instance projection paths and the complete proof streams differ.
* The recorded 4.33.1 build compiled the arithmetic library from source across six rounds, carrying forward successful modules with matching sources and dependencies. The final round completed all 661 proof-side modules. A separate reference compile was reproduced by the release driver with the same object digest. Fourteen linter warnings occurred in eight successful upstream modules. The final local proof modules had none. The first 4.33.1 replay driver failed to elaborate against the older API. [Replay33.lean](lean/Replay33.lean) uses `Lean.Environment.replay` on the same empty starting environment.

## Replay from source

Use a fresh shell and work directory for **each** version. The recorded platform was arm64 macOS with Python 3.14.3 and zstd 1.5.7. Use Python 3.11+ with assertions enabled, Git, zstd and the versioned tools below. Allocate space for Mathlib, several hundred compiled modules, and the proof exports. The commands assume Unix paths and a prebuilt dependency checkout for your chosen version.

* Set `LEAN` to the absolute path of the selected toolchain's `bin/lean`, and `EXPORTER` to [lean4export 076e8e5](https://github.com/leanprover/lean4export/tree/076e8e57707e813375e8f9da8bf989799ace9680) **compiled against that same Lean**. The exporter's own default toolchain differs. With elan, one option in a clean exporter checkout is `lake +leanprover/lean4:v4.33.1 build lean4export` or the corresponding 4.34.1 command. The output is `.lake/build/bin/lean4export`. Our recorded binaries were built from `Export.lean` and `Main.lean` as in [the collection's compiler recipe](../ramanujan-oeis-a000705/certificate/regenerate.py#L116-L134).
* Set `NANODA` to the absolute executable path from `cargo build --locked --release --bin nanoda_bin` in [Nanoda 7aa17cf](https://github.com/ammkrn/nanoda_lib/tree/7aa17cf6d5aca6a298db935f5a317076db2d1e25), normally `target/release/nanoda_bin`. The recorded runs reused the collection's already built binary. The [locked offline build recipe](../ramanujan-oeis-a000705/certificate/build_checker.py) documents its dependencies.
* For the direct proof, set `FC` to an absolute path to [Formal Conjectures 9097e2f](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53), with Mathlib and `FormalConjecturesUtil` built using its [manifest](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/lake-manifest.json). For the standalone build, set `ML` to the absolute path of Mathlib at [d13f23b](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612) with [these dependency revisions](../ramanujan-oeis-a000705/lean/lake-manifest.json). Each project should have its own built dependencies under `.lake/packages`.

Run this common setup at the collection root.

```sh
set -eu
R=results/erdos-ulam
D=$(mktemp -d "$PWD/.ulam.XXXXXX")
export TMPDIR="$D" LEAN EXPORTER NANODA
"$LEAN" --version
set_lean_packages() {
    LEAN_PATH="$1/.lake/build/lib/lean"
    for pkg in "$1"/.lake/packages/*; do
        if test -d "$pkg/.lake/build/lib/lean"; then
            LEAN_PATH="$LEAN_PATH:$pkg/.lake/build/lib/lean"
        fi
    done
    export LEAN_PATH
}
```

**Choose one** of the next two blocks. For 4.33.1, compile the exact target into a fresh directory. The three placeholder warnings in the upstream file are expected.

```sh
test "$(git -C "$FC" rev-parse HEAD)" = 9097e2f90e66d2f6244209cb1c07f7120d17ec53
test "$(git -C "$FC/.lake/packages/mathlib" rev-parse HEAD)" = 0df444a360eaa60ab8c11dca51a86af692955474
set_lean_packages "$FC"
F=FormalConjectures/Wikipedia/ErdosUlamProblem
python3 -IB "$R/verify.py" --target "$FC/$F.lean"
mkdir -p "$D/fc/FormalConjectures/Wikipedia"
"$LEAN" -j1 -DautoImplicit=false -R "$FC" -o "$D/fc/$F.olean" "$FC/$F.lean"
export LEAN_PATH="$D/fc:$LEAN_PATH"
MODULE=Official
COMPARE=compare-pinned
python3 -IB "$R/build.py" --pinned --jobs 2 "$D/build"
```

For 4.34.1 use this block instead.

```sh
set_lean_packages "$ML"
MODULE=Standalone
COMPARE=compare
python3 -IB "$R/build.py" --jobs 2 "$D/build"
```

For either choice, run all checks in that same shell.

```sh
python3 -IB "$R/build.py" --inspect "$D/build"
export LEAN_PATH="$D/build/lib:$LEAN_PATH"
python3 -IB "$R/replay.py" kernel "$MODULE" "$D/kernel"
python3 -IB "$R/replay.py" export "$MODULE" "$D/proof"
python3 -IB "$R/replay.py" export Reference "$D/reference"
A="$D/proof/terms.ndjson.zst"
B="$D/reference/terms.ndjson.zst"
python3 -IB "$R/certificate.py" proof "$A" "$D/checked-proof"
python3 -IB "$R/certificate.py" reference "$B" "$D/checked-reference"
python3 -IB "$R/certificate.py" "$COMPARE" "$A" "$B" "$D/kernel" "$D/compare"
python3 -IB "$R/verify.py" --runs "$D"
```

## Reading the evidence

[receipt.json](evidence/receipt.json) records run IDs, times, exit codes, selected input and output SHA-256 hashes and per-stage receipt digests. The source digest hashes the sorted, compact JSON map from module name to effective source SHA-256. The comparison files also hash the complete canonical declaration tables separately. `proof_sha256` in a **comparison** fingerprints only the short root proof body. `proof_archive` there and `proof_sha256` in the **receipt** identify the compressed export. The [file list](SHA256SUMS) covers this entry except itself.

The published Lean logs omit the initial local path. Each Nanoda transcript combines its result with the selected printed statements, trimming the trailing blank line. The raw job records, machine paths, compiler objects and large proof streams are omitted. The scripts regenerate them. Packaging adjusts paths, records the effective source copies and adds the inventory comparison. We ran that comparison on both original pairs of exports. A fresh replay may give different binary or compression hashes. The final command checks canonical tables and the consistency of that run's own archives and logs.

The integrity check alone cannot establish mathematical truth. The proof checks use the installed toolchains, executable checkers, export pipeline and the three named foundation axioms. They cover the theorem's dependency closure. They do not certify unrelated upstream declarations, all source-to-binary provenance, priority or peer review.
