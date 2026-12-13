# Verification of Erdős 364, strong variant

[Statement](README.md) · [Proof](PROOF.md) · [Build and replay](../../docs/verification.md) · [Provenance](../../docs/sources.md)

Lean checked the strict inequality for every index, including the proof of the underlying linear forms theorem. The project’s mathematical reviews were internal and AI-assisted. The result has not been peer reviewed.

## What the theorem says

For a positive integer, powerful means that every prime divisor occurs at least twice. One exponent works for the entire increasing sequence and all positive triples. The public reference uses a natural index and includes zero, since its finite set of prime factors is empty. Zero contributes one automatic inequality. [GapCorrespondence](../../lean/GapCorrespondence.lean) proves the shift to positive indices. [GapReference](../../lean/GapReference.lean) gives an alternative positive-triple statement in terms of divisibility. [GapTransfer](../../lean/GapTransfer.lean) and [GapCertified](../../lean/GapCertified.lean) prove the match and the resulting theorem.

A triple of consecutive integers would have span two, so the result gives a finite bound on possible starts. That bound is not evaluated. The question of excluding every such triple remains open. The Pell equation $u^2-8v^2=1$ gives infinitely many powerful pairs at distance one. This explains the importance of the second successor.

## Mathematical checks

| Potential failure | Resolution |
|---|---|
| A constant depending arbitrarily on the shifts | The first system fixes the frames, matrices, field, loss and exceptional polynomial before choosing the triple. The second system varies over a finite set of ratios only. |
| Common factors change the radical | The radical counts primes of unequal valuations once. Their support is contained in that of the product of the entries. The estimates hold without a primitiveness assumption. |
| An exceptional curve contains infinitely many triples | The first-coordinate divisibility argument bounds the first term or forces a fixed ratio. In the latter case a new binary exception has only finitely many directions. |
| Wrong direction for the finite-place choice | Choose a first entry of largest valuation. The product of the other two divides the product of differences locally at this prime. Equivalently the total product divides the least common multiple times the product of differences. |
| A bounded error or a finite exceptional prefix spoils the strict claim | The logarithm of any span is at least $\log 2$. A finite maximum absorbs the constants. Taking the reciprocal of one plus that maximum gives strictness at every index. |

The moving-quartic proof in [MovingClosed](../../lean/MovingClosed.lean) uses the same arithmetic theorem. Its constant is uniform in $n,a,b$ at each fixed positive loss. See [the estimates](ESTIMATES.md) for the precise family, the threshold for a specified exponent and an upper bound on any exponent that works at every index.

## Proof-term checks

| Check | Observed result |
|---|---|
| [Lean kernel replay](../../docs/evidence/kernel.txt) | 103,238 declarations reached through types and values, plus 1,186 structural dependencies. The empty kernel at trust level zero accepted all 104,424. No additional axiom, unsafe dependency, partial declaration, comparator or unknown origin appeared. |
| [Lean4Lean replay](../../docs/evidence/lean4lean.txt) | The [Lean-language kernel port](https://github.com/digama0/lean4lean/tree/0048ed71e784ecb5344de3c056cc415e8564f016) added 101,023 declarations and reproduced the same indexed target type and body. Its count excludes 1,778 constructors and 1,623 recursors processed with inductive types. |
| [Nanoda receipt](../../docs/evidence/receipt.json) | The Rust implementation checked the exported indexed proof with 104,424 declarations. See the [checker output](../../docs/evidence/checker.txt) and [selected types](../../docs/evidence/printed.txt). |
| [Statement comparison](../../scripts/Literal.lean) | All 17,226 shared declarations matched the reference. Replacing the second successor by the first, or strict inequality by weak inequality, changed the type fingerprint. |

The common allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. The proof of the target has the form `Gap364.finish Gap364.log_bound`. The logarithmic bound is `Gap364.apply_forms uniformFormsBound`. This separates the elementary case analysis from the exact external theorem.

## Release correspondence

The Lean and Lean4Lean excerpts come from the modular proof during development. For publication, two descriptive words in module comments were changed. The [release comparison](../../docs/evidence/builds.json) records the new source and object digests. The 646 OpenAI modules had been compiled from the pinned sources in a clean build. The publication build reused that upstream tree and compiled the 38 local modules and single-file proof again. The [printed theorem and axiom report](../../docs/evidence/GapStrong.txt) identifies the target. The single-file proof export was compared byte for byte with the checked export.

The single-file proof has a consolidated import list. The modular proof and single-file proof have distinct dependency packaging. A development comparison of the indexed proof graphs matched the names and kinds of all 104,424 declarations after accounting for 45 module-private names. The remaining proof-syntax differences were 18 binder hints and four choices between definitionally equal proofs of the ordered-ring instance on the naturals. Neither the Rust checker nor the literal target comparison uses any name substitution.

The checker receipt covers the indexed theorem in the single-file build. Additional positive-integer and moving-form theorems are included in the modular build. These checks do not establish historical priority or certify the implementations of the checkers. Trust assumptions include the formal foundations, implementations, translation to the export format, correspondence of the statement and local toolchains.
