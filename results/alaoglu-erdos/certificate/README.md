# Check the Alaoglu–Erdős certificate offline

The [v1.2.0 certificate](https://github.com/evnsnclr/solved-conjectures/releases/download/v1.2.0/alaoglu-erdos-certificate.tar)
contains two compressed Lean exports and source for the independent Nanoda checker.
The Git checkout contains the verification scripts. The download adds the proof
terms, Nanoda source, all 28 locked dependencies, notices and a citation.
Check the archive against the [release checksums](https://github.com/evnsnclr/solved-conjectures/blob/v1.2.0/results/alaoglu-erdos/SHA256SUMS)
before running code.

## Replay

Use a 64-bit Unix-like system with Python 3.11+, zstd, Rust, Cargo and a
linker. The recorded run used Apple Silicon macOS and Rust 1.94.0.
No Lean installation or network is needed for these steps. In a fresh
directory, extract the archive and enter `alaoglu-erdos-certificate`.
Run the following commands there. Linux users can use `sha256sum -c` for
the first check.

```sh
set -eu
shasum -a 256 -c SHA256SUMS
python3 -IB build_checker.py --build checker
bin="$PWD/checker/target/release/nanoda_bin"
python3 -IB verify.py --mode reference --checker "$bin" --out reference-check
python3 -IB verify.py --mode proof --checker "$bin" --out proof-check
python3 -IB verify.py --mode compare --out comparison
```

Use new output directories for repeats. The builder verifies the Nanoda
source hash and every package against Cargo.lock before a frozen offline build.
The two kernel invocations permit exactly `propext`, `Classical.choice` and
`Quot.sound`. Nanoda enables its natural number and string extensions.
Each command must exit zero. Each of the three verification stages writes
`pass.json` only after its checks succeed.

| Stage | Expected result |
| --- | --- |
| Reference | 18,086 declarations checked |
| Proof | 134,319 declarations checked for both proofs together |
| Comparison | 18,082 shared declarations, zero mismatches, two distinct controls |

## What to inspect

The [reference](Reference.lean) imports only Mathlib. Compare it with the
[original statement](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/Wikipedia/ColossallyAbundantNumber.lean#L177-L185)
and [OpenAI's ordinary four exponentials theorem](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Exponential/FourExponentials.lean#L31-L34).
The checker prints the theorems in `proof-check/printed.txt` without their
bodies. The exported stream includes the proof terms.

The comparison checks the two root types, the R1.H1 definition and the
upstream theorem type against the reference bodies. One control replaces
distinct primes by equal primes. The other uses the first exponential index
twice. Neither is asserted. [Expected counts and digests](expected.json)
identify this release. SHA-256 fingerprints retain constant names, bound
variable indices and universe levels. They ignore binder labels, binder hints
and the nondependency flag on let expressions. The comparison checks statement
correspondence separately from type checking.

Both exports use Lean 4.34.1 and Mathlib d13f23b723b8a846827a245b89c10fc7d3f11612.
The check depends on Nanoda, the export encoding, the tools used to build
and run it, and the interpretation of the reference definitions. See
[proof, contributors and review](https://github.com/evnsnclr/solved-conjectures/tree/v1.2.0/results/alaoglu-erdos)
for the complementary Lean replay and the scope of this verified corollary.
