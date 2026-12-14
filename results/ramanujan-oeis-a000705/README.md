# Ramanujan’s prime ratios with every maximizer retained

**Verified corollary** · [Proof](PROOF.md) · [Three-page PDF](proof/prime-ratios.pdf) · [Lean theorem](lean/RamanujanOEIS.lean) · [Verification](REVIEW.md) · [BibTeX](CITATION.bib)

The first eight terms of [OEIS A000705](https://oeis.org/A000705) are
**2, 3, 2, 5, 2, 3, 7, 2**. Their successive products are
2, 6, 12, 60, 120, 360, 2520 and 5040. Why must every multiplier be prime?

For a positive integer $x$, let $d(x)$ count its positive divisors. Keep
$x$ if it maximizes $d(k)/k^t$ over all positive integers $k$ for some
real $t>0$. At a tie, keep every maximizer.

**Theorem.** If $m<n$ are consecutive among the integers kept, then $n=pm$
for a prime $p$. This includes the first step from 1 to 2.

The [MathOverflow formulation](../ramanujan-mo-281938/) selects the largest
winner at a tie. At $t=1$ both 1 and 2 maximize the score, so the two
rules already differ at that exponent. The proof here starts from the
all-maximizers rule. The [OEIS domain argument](lean/OEIS/Domain.lean)
then removes 1 as both candidate and competitor, as required by
[A002201](https://oeis.org/A002201). The [indexed result](lean/Sequence.lean)
and [uniqueness theorem](lean/Prefix.lean) establish that the prefix
products determine a unique sequence of prime multipliers starting at 2.

## Contribution and credit

Evan Sinclair Smith directed this work with OpenAI Codex. The collection
acknowledges research assistance from OpenAI Codex and Anthropic Claude Code.
The [formal question](arithmetic/question.lean.txt) is by @Dugongue.
[The reduction](lean/OEIS/Reduction.lean) by @Gallium71 and [H1](lean/OEIS/H1.lean)
by @DPS0340 leave a possible simultaneous tie at two primes. [H2](lean/Threshold.lean)
rules it out for every positive real exponent using the
[Alaoglu–Erdős theorem](../alaoglu-erdos/), which uses OpenAI’s four
exponentials theorem. The contribution includes H2, the composition,
the OEIS interpretation and verification. See the [full credits](lean/CREDITS.md)
and [notices](NOTICE). No priority or external peer review is claimed.

## Reproduce

[Download the verification files](https://github.com/evnsnclr/solved-conjectures/releases/tag/v1.4.0)
and follow the [offline check](REVIEW.md#offline-check). The certificate
includes both exported proof terms and a Rust checker. The [source build](lean/README.md)
uses Lean 4.34.1. A [smaller check](arithmetic/README.md) covers the
definitions, tie convention and positive rational case.

## How to cite

```bibtex
@misc{smith2026oeisa000705,
  author       = {Evan Sinclair Smith},
  title        = {Prime ratios of consecutive superior highly composite numbers with all maximizers retained},
  year         = {2026},
  howpublished = {Solved Conjectures, version 1.4.0},
  url          = {https://github.com/evnsnclr/solved-conjectures/tree/v1.4.0/results/ramanujan-oeis-a000705},
  note         = {Verified corollary of the {Alaoglu--Erd{\H{o}}s} rational prime-powers theorem, {OEIS} {A000705}}
}
```
