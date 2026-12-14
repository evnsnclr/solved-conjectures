# Solved Conjectures

Mathematical proofs and verified consequences collected by [Evan Sinclair Smith](https://github.com/evnsnclr) ([ORCID](https://orcid.org/0009-0007-9097-275X)). Each entry identifies the exact question, the work contributed here and the results it builds on.

Research assistance from OpenAI Codex and Anthropic Claude Code.

## Results

| Problem | Contribution | Proof | Lean 4 | Independent kernel | Citation |
| --- | --- | --- | --- | --- | --- |
| [Erdős 364, strong variant](results/erdos-364-strong/) | Research proof | [Gaps between powerful numbers](results/erdos-364-strong/PROOF.md) | [Verified](results/erdos-364-strong/REVIEW.md) · [Source](lean/GapStrong.lean) | [Nanoda](docs/verification.md#offline-proof-check) | [BibTeX](results/erdos-364-strong/CITATION.bib) |
| [Alaoglu–Erdős](results/alaoglu-erdos/) | Verified corollary | [Two rational powers of distinct primes](results/alaoglu-erdos/PROOF.md) | [Verified](results/alaoglu-erdos/REVIEW.md) · [Source](results/alaoglu-erdos/lean/AlaogluErdos.lean) | [Nanoda](results/alaoglu-erdos/REVIEW.md#offline-check) | [BibTeX](results/alaoglu-erdos/CITATION.bib) |
| [Ramanujan, MO 281938](results/ramanujan-mo-281938/) | Verified corollary | [Prime ratios of superior highly composite numbers](results/ramanujan-mo-281938/PROOF.md) | [Verified](results/ramanujan-mo-281938/REVIEW.md) · [Source](results/ramanujan-mo-281938/lean/RamanujanMO.lean) | [Nanoda](results/ramanujan-mo-281938/REVIEW.md#offline-check) | [BibTeX](results/ramanujan-mo-281938/CITATION.bib) |
| [Ramanujan, OEIS A000705](results/ramanujan-oeis-a000705/) | Verified corollary | [Prime ratios with every maximizer retained](results/ramanujan-oeis-a000705/PROOF.md) | [Verified](results/ramanujan-oeis-a000705/REVIEW.md) · [Source](results/ramanujan-oeis-a000705/lean/RamanujanOEIS.lean) | [Nanoda](results/ramanujan-oeis-a000705/REVIEW.md#offline-check) | [BibTeX](results/ramanujan-oeis-a000705/CITATION.bib) |
| [Büchi’s problem over the integers](results/buchi/) | Research proof | [A uniform square test](results/buchi/PROOF.md) | [Verified](results/buchi/VERIFICATION.md) · [Source](results/buchi/lean/BuchiRoot.lean) | [Nanoda and Lean4Lean](results/buchi/VERIFICATION.md#what-the-recorded-runs-establish) | [BibTeX](results/buchi/CITATION.bib) |

## How to read the categories

- **Research proof** — The project develops a mathematical argument for the stated problem or variant.
- **Verified corollary** — The project connects an established implication to a stronger theorem and checks the resulting proof end to end.
- **Formalization or reproduction** — The project translates a known argument into Lean or independently reproduces an existing result.

The category describes the contribution. The verification columns link to machine checks. Each result documents its own scope, sources and review status. A kernel check establishes neither priority nor peer review.

To check the release files, follow the instructions for [Erdős 364 Strong](docs/verification.md), [Alaoglu–Erdős](results/alaoglu-erdos/REVIEW.md#check-the-files), [Ramanujan MO 281938](results/ramanujan-mo-281938/REVIEW.md#offline-check) or [Ramanujan OEIS A000705](results/ramanujan-oeis-a000705/REVIEW.md#offline-check). Those four entries include a separate offline check of the proof terms. For [Büchi’s problem](results/buchi/VERIFICATION.md), the source build also supports kernel replay and proof export.

## How to cite

Use the BibTeX link in the table to cite an individual contribution. Please also credit the original sources listed with each proof. The entry below cites the collection. [Download CITATION.bib](CITATION.bib)

```bibtex
@misc{smith2026solvedconjectures,
  author       = {Evan Sinclair Smith},
  title        = {Solved Conjectures},
  year         = {2026},
  howpublished = {GitHub repository},
  url          = {https://github.com/evnsnclr/solved-conjectures},
  note         = {Mathematical proofs and {Lean} formalizations}
}
```
