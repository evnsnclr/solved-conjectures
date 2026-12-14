# Verification of MathOverflow 281938

[Proof](PROOF.md) · [Root](lean/RamanujanMO.lean) · [Exact reference](lean/ExactReference.lean) · [Release](https://github.com/evnsnclr/solved-conjectures/releases/tag/v1.3.0)

The [original statement](https://github.com/lefttosolve2/open-math-agents/blob/efd9f219734fd1719e0741ccba32058836d4cb1f/statements/mo-281938.lean) includes the step from 1 to 2. The [type checks](lean/CheckRoot.lean) compare the formalization with a separate reference. The [kernel log excerpt](evidence/kernel.txt) records the main theorem and the separate structural equivalence. The [rebuild audit](evidence/rebuild.txt) covers all 800 OpenAI modules.

Nanoda checked the [proof](evidence/proof-checker.txt) and [reference](evidence/reference-checker.txt) separately. The [comparison](evidence/comparison.json) matched 18,696 shared declarations after normalization. Binder names and implicit flags varied in exported terms. Strict comparison before export agreed. The separate structural equivalence was checked in Lean only.

## Offline check

The [Lean rebuild](lean/README.md) uses Lean 4.34.1 and pinned Mathlib. For an independent kernel check, download the frozen archives with GitHub CLI from this result directory. The offline check needs Python 3.11+, zstd, Rust, Cargo and a linker.

```sh
set -eu
mkdir downloads
cp SHA256SUMS downloads/
cd downloads
gh release download v1.3.0 --repo evnsnclr/solved-conjectures --pattern 'mo-281938*'
shasum -a 256 -c SHA256SUMS
tar xf mo-281938-certificate.tar
cd certificate
shasum -a 256 -c SHA256SUMS
sh check.sh "$PWD/verified"
```

Lean at trust level zero and Nanoda checked 134,589 declarations. The only axioms were `propext`, `Classical.choice` and `Quot.sound`. A separate Codex reviewer checked the argument, reran Nanoda and audited the rebuild. This is local machine verification. No human peer review or Left to Solve acceptance is claimed. The standalone proof imports a theorem outside that project's allowed step imports.

The archives retain the original prepublication wording and checksums. All Lean files match the frozen source archive.
