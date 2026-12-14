# Solved Conjectures

Mathematical proofs and verified consequences collected by [Evan Sinclair Smith](https://github.com/evnsnclr) ([ORCID](https://orcid.org/0009-0007-9097-275X)). Each entry identifies the exact question, the work contributed here and the results it builds on.

Research assistance from OpenAI Codex and Anthropic Claude Code.

## Results

| Problem | Contribution | Proof | Lean 4 | Independent kernel | Citation |
| --- | --- | --- | --- | --- | --- |
| [Erdős 364, strong variant](results/erdos-364-strong/) | Research proof | [Gaps between powerful numbers](results/erdos-364-strong/PROOF.md) | [Verified](results/erdos-364-strong/REVIEW.md) · [Source](lean/GapStrong.lean) | [Nanoda](docs/verification.md#offline-proof-check) | [BibTeX](results/erdos-364-strong/CITATION.bib) |
| [Tarski’s exponential function problem](results/tarski-exponential/) | Formalization | [Decidability of the real exponential field](results/tarski-exponential/PROOF.md) | [Verified](results/tarski-exponential/VERIFY.md) · [Source](results/tarski-exponential/tarski/native/lean/Full.lean) | [Nanoda](results/tarski-exponential/tarski/root/evidence/printed.txt) | [BibTeX](results/tarski-exponential/CITATION.bib) |
| [Alaoglu–Erdős](results/alaoglu-erdos/) | Verified corollary | [Two rational powers of distinct primes](results/alaoglu-erdos/PROOF.md) | [Verified](results/alaoglu-erdos/REVIEW.md) · [Source](results/alaoglu-erdos/lean/AlaogluErdos.lean) | [Nanoda](results/alaoglu-erdos/REVIEW.md#offline-check) | [BibTeX](results/alaoglu-erdos/CITATION.bib) |
| [Ramanujan, MO 281938](results/ramanujan-mo-281938/) | Verified corollary | [Prime ratios of superior highly composite numbers](results/ramanujan-mo-281938/PROOF.md) | [Verified](results/ramanujan-mo-281938/REVIEW.md) · [Source](results/ramanujan-mo-281938/lean/RamanujanMO.lean) | [Nanoda](results/ramanujan-mo-281938/REVIEW.md#offline-check) | [BibTeX](results/ramanujan-mo-281938/CITATION.bib) |
| [Ramanujan, OEIS A000705](results/ramanujan-oeis-a000705/) | Verified corollary | [Prime ratios with every maximizer retained](results/ramanujan-oeis-a000705/PROOF.md) | [Verified](results/ramanujan-oeis-a000705/REVIEW.md) · [Source](results/ramanujan-oeis-a000705/lean/RamanujanOEIS.lean) | [Nanoda](results/ramanujan-oeis-a000705/REVIEW.md#offline-check) | [BibTeX](results/ramanujan-oeis-a000705/CITATION.bib) |
| [OEIS A110464](results/oeis-a110464/) | Verified corollary | [Prime ratios of oddly colossally abundant numbers](results/oeis-a110464/PROOF.md) | [Verified](results/oeis-a110464/VERIFY.md) · [Source](results/oeis-a110464/lean/OddCA.lean) | [Nanoda](results/oeis-a110464/evidence/nanoda.txt) | [BibTeX](results/oeis-a110464/CITATION.bib) |
| [Erdős–Ulam](results/erdos-ulam/) | Verified corollary | [Rational distances in the plane](results/erdos-ulam/PROOF.md) | [Verified](results/erdos-ulam/VERIFY.md) · [Source](results/erdos-ulam/lean/Official.lean) | [Nanoda](results/erdos-ulam/evidence/4.33.1/nanoda.txt) | [BibTeX](results/erdos-ulam/CITATION.bib) |
| [Szpiro’s conjecture](results/szpiro/) | Verified corollary | [Discriminant bound over the rationals](results/szpiro/PROOF.md) | [Verified](results/szpiro/VERIFY.md) · [Source](results/szpiro/lean/Root.lean) | [Nanoda](results/szpiro/nanoda.txt) | [BibTeX](results/szpiro/CITATION.bib) |
| [Polynomial bijections, MO 21003](results/mo-21003/) | Verified corollary | [The rational plane and the rational line](results/mo-21003/PROOF.md) | [Verified](results/mo-21003/VERIFY.md) · [Source](results/mo-21003/curve/ExactRoot.lean) | [Nanoda](results/mo-21003/evidence/checker.txt) | [BibTeX](results/mo-21003/CITATION.bib) |

## How to read the categories

- **Research proof** — The project develops a mathematical argument for the stated problem or variant.
- **Verified corollary** — The project connects an established implication to a stronger theorem and checks the resulting proof end to end.
- **Formalization or reproduction** — The project translates a known argument into Lean or independently reproduces an existing result.

The category describes the contribution. The verification columns link to machine checks. Each result documents its own scope, sources and review status. A kernel check establishes neither priority nor peer review.

To check the release files, follow the instructions for [Erdős 364 Strong](docs/verification.md), [Alaoglu–Erdős](results/alaoglu-erdos/REVIEW.md#check-the-files), [Ramanujan MO 281938](results/ramanujan-mo-281938/REVIEW.md#offline-check) or [Ramanujan OEIS A000705](results/ramanujan-oeis-a000705/REVIEW.md#offline-check). Those four entries include offline proof certificates. For [OEIS A110464](results/oeis-a110464/VERIFY.md), [Erdős–Ulam](results/erdos-ulam/VERIFY.md) and [Szpiro](results/szpiro/VERIFY.md), the verification scripts regenerate the proof export from source.

For [Tarski’s exponential function problem](results/tarski-exponential/VERIFY.md), combine the included proof extension with the pinned public Schanuel export or rebuild the proof in the original Formal Conjectures environment.

For [MO 21003](results/mo-21003/VERIFY.md), rebuild the dependencies from source and compare the complete conclusion with an independent statement.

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
