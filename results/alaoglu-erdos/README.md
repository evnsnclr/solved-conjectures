# Alaoglu–Erdős · Two rational powers of distinct primes

**Verified corollary of four exponentials** · [Proof](PROOF.md) · [Lean 4](lean/AlaogluErdos.lean) · [Checks](REVIEW.md) · [Sources](SOURCES.md) · [BibTeX](CITATION.bib)

Can a noninteger real exponent turn two different primes into rational numbers? A single prime is easy. For instance, $2^{\log_2 3}=3$. Requiring a second prime to work for the same exponent changes the answer.

**Theorem.** Let $p$ and $q$ be distinct primes and $x$ any real number. Then

```math
p^x, q^x \in \mathbb{Q} \quad\Longrightarrow\quad x\in\mathbb{Z}.
```

[Alaoglu and Erdős asked the question in 1944](https://users.renyi.hu/~p_erdos/1944-03.pdf#page=3). If $x$ were irrational, four exponentials would force at least one of $p,q,p^x,q^x$ to be transcendental. Once $x$ is rational, the exponent of $p$ in the factorization of the rational number $p^x$ recovers $x$ as an integer. This includes $x=0$ and negative exponents.

## Contribution

[Evan Sinclair Smith](https://github.com/evnsnclr) directed the integration and verification with research assistance from OpenAI Codex. [Lagarias](https://arxiv.org/pdf/math/0008177v2#page=5) recorded the conditional argument in 2001. [OpenAI](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Exponential/FourExponentials.lean#L31-L34) supplied the four exponentials theorem. The Lean proofs combine [LordMike’s reduction](https://github.com/lefttosolve2/open-math-agents/pull/13036) with [ppleskov’s rational step](https://github.com/lefttosolve2/open-math-agents/pull/24685) or [fluxxnexus’s valuation proof](https://github.com/lefttosolve2/open-math-agents/pull/32555) with [hafidh561’s import edit](https://github.com/lefttosolve2/open-math-agents/pull/41446).

Both proofs establish [the exact real-exponent statement on Left to Solve](https://lefttosolve.com/p/ColossallyAbundantNumber.alaoglu_erdos_prime_powers_rational_conjecture). Lean replayed the primary proof from an empty kernel. Nanoda checked both proofs together. We make no claim of priority, external peer review or acceptance by Left to Solve.

## Reproduce the result

| Download | What it provides |
| --- | --- |
| [Lean source · 2.6 MB](https://github.com/evnsnclr/solved-conjectures/releases/download/v1.2.0/alaoglu-erdos-lean.tar.gz) | [Build instructions](lean/README.md), 800 upstream modules, two proofs and the kernel replay driver |
| [Offline certificate · 251 MB](https://github.com/evnsnclr/solved-conjectures/releases/download/v1.2.0/alaoglu-erdos-certificate.tar) | [Replay instructions](certificate/README.md), proof terms, reference statements and checker source. No Lean installation required |
| [SHA-256 digests](SHA256SUMS) | Integrity checks for both downloads and the standalone citation |

## Citation

This entry cites the integration and verification. See [sources and credit](SOURCES.md) for the original mathematical and formal contributions.

```bibtex
@misc{smith2026alaoglu,
  author       = {Evan Sinclair Smith},
  title        = {Two rational powers of distinct primes: a verified corollary of four exponentials},
  year         = {2026},
  howpublished = {Solved Conjectures, version 1.2.0},
  url          = {https://github.com/evnsnclr/solved-conjectures/tree/v1.2.0/results/alaoglu-erdos},
  note         = {{Lean} integration and verification of the {Alaoglu--Erd{\H{o}}s} rational prime-powers conjecture}
}
```
