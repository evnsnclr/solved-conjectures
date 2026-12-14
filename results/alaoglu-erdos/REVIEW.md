# Verification of the Alaoglu–Erdős rational prime-powers conjecture

[Problem and result](README.md) · [Proof](PROOF.md) · [Contributors](SOURCES.md) · [Release files](https://github.com/evnsnclr/solved-conjectures/releases/tag/v1.2.0)

The exact [Left to Solve statement](https://lefttosolve.com/p/ColossallyAbundantNumber.alaoglu_erdos_prime_powers_rational_conjecture) is proved in [AlaogluErdos.lean](lean/AlaogluErdos.lean). It quantifies over distinct natural primes and all real exponents, includes two separate rational witnesses and concludes with an integer witness. This is the rational prime-powers question. The prime-ratio conjecture for consecutive colossally abundant numbers is a separate statement.

## Statement checks

[Reference.lean](lean/Reference.lean) defines the two propositions using only Mathlib. It assumes neither. The proof does not import the Formal Conjectures placeholder or a challenge file.

1. On Lean 4.33.1, [DestinationTypes.lean](evidence/DestinationTypes.lean) compared the actual [FC target](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/Wikipedia/ColossallyAbundantNumber.lean#L181-L185) and R1.H1 to those propositions by reflexivity. This test needs the pinned FC and LTS modules.
2. On Lean 4.34.1, [CheckRoot.lean](lean/CheckRoot.lean) compared the primary and alternate theorems to the same reference source, and checked the four exponentials type and assignment. [Eight axiom reports](evidence/axioms.json) each list only `propext`, `Classical.choice` and `Quot.sound`.
3. A separately exported Mathlib reference lets the offline checker compare both proof statements and all shared declarations. The two negative controls replace distinctness by equality and replace the second exponential index by the first. Both changes produce different fingerprints.

## Proof checks

| Check | Outcome | Evidence |
| --- | --- | --- |
| Empty Lean kernel at trust level zero | 134,316 declarations for the primary theorem, zero generated extras | [Replay output](evidence/kernel.txt) |
| Nanoda, independent implementation | 134,319 declarations for the union of both proofs | [Checker output](evidence/proof-checker.txt) · [Statements](evidence/proof-printed.txt) |
| Nanoda, separate reference | 18,086 declarations | [Checker output](evidence/reference-checker.txt) · [Statements](evidence/reference-printed.txt) |
| Statement comparison | 18,082 common declarations, zero mismatches, two controls distinguished | [Comparison record](evidence/comparison.json) |

[Lean replay](lean/Replay.lean) followed types and bodies from the primary theorem, including the path through the ordinary four exponentials theorem to logarithm independence. It checked 132,739 directly reachable declarations and 1,577 further support declarations from a total of 3,842 contributing modules. No unsafe, partial, comparator or unattributed declaration appeared. The alternate proof adds exactly `OMA.currentH2`, `OMA.currentH2.match_1_1` and `OMA.rootWithCurrentH2` to the [inventory](evidence/inventory.txt).

The [receipt](evidence/receipt.json) records versions, digests and exits. The displayed Lean kernel log omits the initial line with a local path. Nanoda omits proof bodies in its printed text for readability. The terms it checks include the bodies.

## Check the files

From the repository root, run `python3 -IB results/alaoglu-erdos/check_release.py` with Python 3.11 or newer. Add `--assets /path/to/downloads` to check all four release files. This compares the source, recorded evidence and optional downloads, assuming a trusted checkout. To check the proof terms themselves, run the offline replay below.

## Offline check

Download the [four files for v1.2.0](https://github.com/evnsnclr/solved-conjectures/releases/tag/v1.2.0) into a fresh directory. Compare the checksums to [the copy in this tag](SHA256SUMS). From the directory containing the downloads, run

```sh
set -eu
shasum -a 256 -c SHA256SUMS
tar -xf alaoglu-erdos-certificate.tar
cd alaoglu-erdos-certificate
shasum -a 256 -c SHA256SUMS
python3 -IB build_checker.py --build checker
bin="$PWD/checker/target/release/nanoda_bin"
python3 -IB verify.py --mode reference --checker "$bin" --out reference-check
python3 -IB verify.py --mode proof --checker "$bin" --out proof-check
python3 -IB verify.py --mode compare --out comparison
```

Use Python 3.11+, zstd, a recent Rust toolchain with Cargo, and a linker. On Linux, `sha256sum -c` also works. The [offline instructions](certificate/README.md) describe each receipt and the comparison procedure. No Lean installation or network is required after download. The proof exports use [lean4export 076e8e57](https://github.com/leanprover/lean4export/tree/076e8e57707e813375e8f9da8bf989799ace9680). The verifier builds [Nanoda 0.4.33](https://github.com/ammkrn/nanoda_lib/tree/7aa17cf6d5aca6a298db935f5a317076db2d1e25) from source and checks the pinned crate hashes. It rejects any other axiom.

## Lean build and trust limits

See the [source instructions](lean/README.md) to build the project and replay the primary theorem. Lean 4.34.1 used the pinned, precompiled Mathlib dependencies. The cache requires trust in the uploaders. The two kernel checks directly address the proof terms used here. They still rely on the checkers and toolchains, and on the interpretation of the formal definitions.

The original upstream import graph included 4,807 OpenAI modules. We checked those source identities and built a selection of 800 unchanged modules with the [documented assembly excerpt](SOURCES.md#the-transcendence-input). The first build reused 192 matching objects. Recompiling those plus their shared dependency produced 965 byte-identical files, including all companion files. Of the 800 modules, 597 contributed declarations to the primary proof. The scope is this application, with no claim to have checked the full upstream manuscript.

The mathematical and artifact reviews were internal and AI-assisted. A nonauthor reviewer checked the source mapping, inventories, logs and archive digests. The reviewer did not independently run the kernels. Independent kernel checking and external peer review are separate.

## Left to Solve

The [local checker at 668073a](https://github.com/lefttosolve2/open-math-agents/blob/668073a07a1a2c3555239fc30f6dade0e3ad2336/tools/check.sh) accepted R1 and both H2 versions on its Lean 4.33.1 pin. Its [import rule](https://github.com/lefttosolve2/open-math-agents/blob/668073a07a1a2c3555239fc30f6dade0e3ad2336/tools/lint.py#L885-L899) rejected this [diagnostic H1 file](evidence/RejectedH1.lean.txt) before compilation. Only Mathlib imports may follow the required reduction. [Recorded local outcomes](evidence/destination.json). The verified proof is a standalone build with no claim of LTS acceptance.
