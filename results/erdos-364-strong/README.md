# Erdős 364 · Gaps between powerful numbers

**Solved by [Evan Sinclair Smith](https://github.com/evnsnclr) ([ORCID](https://orcid.org/0009-0007-9097-275X)).**

Research assistance from OpenAI Codex and Anthropic Claude Code.

[Proof](PROOF.md) · [Lean 4](../../lean/GapStrong.lean#L25-L28) · [Verification](REVIEW.md) · [Sources](../../docs/sources.md) · [BibTeX](CITATION.bib)

A positive integer $n$ is *powerful* if $p^2\mid n$ for every prime $p$ dividing $n$. The sequence begins

```math
1,\ 4,\ 8,\ 9,\ 16,\ 25,\ 27,\ 32,\ 36,\ 49,\ 64,\ldots
```

Two powerful numbers can be just one apart, as 8 and 9 are. How close can three of them get?

**Theorem.** Write $`n_k`$ for the $`k`$th positive powerful number. There is a real $`c>0`$ such that

```math
n_{k+2}-n_k>n_k^c \qquad (k\ge 1).
```

This answers the polynomial question [Erdős asked in 1976, p. 31](https://users.renyi.hu/~p_erdos/1976-39.pdf#page=7). The same exponent works for every triple $`x<y<z`$ of positive powerful numbers, giving $`z-x>x^c`$. The proof gives no numerical value for $`c`$.

[Problem 364](https://www.erdosproblems.com/364) also asks whether three consecutive integers can all be powerful. Such a triple would have span two, forcing its first term below $`2^{1/c}`$. Whether any such triple exists remains open.

## Proof idea

Write the triple as $`n,n+a,n+b`$. A theorem on linear forms bounds $`n`$ by a power of $`b`$ up to a constant, except when a fixed polynomial vanishes at $`(n,a,b)`$. On that exceptional set, divide out the largest common power of the first variable. The remaining equation gives $`n\mid F(a,b)`$ for a nonzero homogeneous binary form $`F`$.

If $`F(a,b)\ne0`$, divisibility gives the bound. Otherwise $`a/b`$ is one of finitely many roots of $`F(T,1)`$. A second application of the theorem treats each ratio. Finiteness lets us choose one exponent for all triples.

[Read the proof](PROOF.md) or [check the Lean formalization](../../docs/verification.md). The [related estimates](ESTIMATES.md) cover moving quartics and restrictions on the exponent.

## Citation

Our proof uses [OpenAI’s linear forms theorem](../../docs/sources.md#the-arithmetic-input). The [source notes](../../docs/sources.md#earlier-bounds-and-contributions) credit earlier work on Left to Solve, including the finite-ratio reduction by `@0thomas`. This result has been checked locally and has not been peer reviewed.

```bibtex
@misc{smith2026erdos364,
  author       = {Evan Sinclair Smith},
  title        = {A polynomial lower bound for the span of three powerful numbers},
  year         = {2026},
  howpublished = {Solved Conjectures, version 1.1.1},
  url          = {https://github.com/evnsnclr/solved-conjectures/tree/v1.1.1/results/erdos-364-strong},
  note         = {{Erd{\H{o}}s} 364, strong variant. Proof and {Lean} formalization}
}
```
