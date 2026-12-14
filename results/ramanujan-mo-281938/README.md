# Ramanujan’s prime ratios

Every superior highly composite number after 1 is the preceding one multiplied by a prime. The sequence begins 1, 2, 6, 12, 60, 120. The first five multipliers are 2, 3, 2, 5, 2.

[Read the proof](PROOF.md) · [Lean theorem](lean/RamanujanMO.lean) · [Verification archives](https://github.com/evnsnclr/solved-conjectures/releases/tag/v1.3.0)

[MathOverflow 281938](https://mathoverflow.net/questions/281938) asks about a gap in Ramanujan’s argument. For each positive exponent, [the definition](lean/MO/Definitions.lean) takes the largest integer maximizing the divisor count divided by that integer raised to the exponent. The issue is whether two distinct primes can change exponent together.

[H3](lean/MO/H3.lean) rules out simultaneous changes at irrational parameters using the [Alaoglu–Erdős prime-powers theorem](../alaoglu-erdos/), proved here using OpenAI’s four exponentials result. [R1](lean/MO/R1.lean) handles rational parameters and combines H1, H2 and H3. The resulting theorem is unconditional.

```lean
∀ j : ℕ, ∃ p : ℕ, p.Prime ∧ Nat.nth IsSHC (j + 1) = p * Nat.nth IsSHC j
```

**Verified corollary** · [Verification and evidence](REVIEW.md) · [BibTeX](CITATION.bib)

## Credit

Evan Sinclair Smith directed the work with OpenAI Codex. The [detailed credits](lean/README.md#sources-and-modifications) identify the statement, reduction, earlier proofs, four exponentials source, changes and licenses. The contribution here includes H3, the composition, a [converse](lean/Obstruction.lean) and verification.

The collection acknowledges research assistance from OpenAI Codex and Anthropic Claude Code.

## How to cite

```bibtex
@misc{smith2026ramanujan,
  author       = {Evan Sinclair Smith},
  title        = {Prime ratios of consecutive superior highly composite numbers},
  year         = {2026},
  howpublished = {Solved Conjectures, version 1.3.0},
  url          = {https://github.com/evnsnclr/solved-conjectures/tree/v1.3.0/results/ramanujan-mo-281938},
  note         = {Verified corollary of the {Alaoglu--Erd{\H{o}}s} rational prime-powers theorem, {MathOverflow} 281938}
}
```
