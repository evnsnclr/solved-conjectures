# The Erdős–Ulam rational distance problem

**Verified corollary** · [Proof](PROOF.md) · [Four-page PDF](proof/Proof.pdf) · [Lean theorem](lean/Official.lean) · [Verification](VERIFY.md) · [Sources](SOURCES.md) · [Review](REVIEW.md)

**No dense subset of the Euclidean plane has all pairwise distances rational.**

The requirement concerns distances themselves. The rational grid is dense and has rational *squared* distances. Its points $(0,0)$ and $(1,1)$ are already at distance $\sqrt{2}$.

The [Formal Conjectures question](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/Wikipedia/ErdosUlamProblem.lean#L44-L58) is an existence statement. The [direct Lean proof](lean/Official.lean) gives its negation.

```lean
theorem OMA.disproof : ¬ (type_of% @ErdosUlamProblem.erdos_ulam_problem) :=
  Ulam.plane_nonexistence
```

## Why the distances matter

Suppose such a dense set exists. After a similarity, all points and their complex conjugates lie in one number field. Mark 47 distinct points $a_j$. For any other point $z$ the product $(z-a_j)(\bar z-\bar a_j)$ is a nonzero square, so its order at every prime ideal is even.

Consider a prime where both factors are integral and at least one vanishes modulo the prime. If just one vanishes, its order is at least two. If both vanish, then $(z,\bar z)$ reduces to $(a_j,\bar a_j)$. One polynomial through all 47 marked pairs detects these simultaneous contacts away from finitely many bad primes.

Combining this count with a number-field height inequality forces all but finitely many points onto the zero set of a nonzero polynomial in the two real coordinates. Such a set cannot be dense. The [full proof](lean/Ulam.lean) also gives the [complex formulation](lean/Ulam.lean#L1056-L1059) of [Erdős #212](https://www.erdosproblems.com/212).

## Contribution and checks

Earlier Lean proofs of the same negative answer appear in [Max Guillabert’s CRX project](https://github.com/max-otc/crx-erdos-212/blob/40dddfdda7c8c79aacaaa7ab5bf20b5e92568da3/Solution.lean#L17-L19) and [An Xiru’s formalization](https://github.com/dawncx0825/jsp-000196-erdos-212-lean/blob/fb16a5ccc159faad1444191414e7dc13c8e8871a/JSP196/Main.lean#L13-L19) of [Peilin Liu’s six-point argument](https://github.com/peilinliu66-dev/number-theory-notes/blob/9a5d202c80bca172d41f5913a1bfb2f5827eee87/JSP-000196.md#L14-L48). See [Earlier proofs](SOURCES.md#earlier-proofs) for the different approaches.

The argument specializes [Hector Pasten's Theorems 7.1 and 8.1](https://people.math.harvard.edu/~hpasten/preprints/DefUlam.pdf#page=20). It derives the required number-field inequality from [OpenAI's formal linear forms theorem](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Vojta/Unbounded/LinearForms/Bounds.lean#L23-L25). No conjectural premise remains in the Lean conclusion.

| Build | Fresh Lean kernel | Nanoda | Shared declarations matching a separate reference |
| --- | ---: | ---: | ---: |
| [Original question, Lean 4.33.1](lean/Official.lean) | 105,028 | 105,028 | 16,727 |
| [Standalone, Lean 4.34.1](lean/Standalone.lean) | 105,373 | 105,373 | 16,771 |

Both checks cover the reachable arithmetic proofs. The only axioms are `propext`, `Classical.choice` and `Quot.sound`. The [verification guide](VERIFY.md) records the compatibility changes, controls and trust limits.

Evan Sinclair Smith directed this investigation with OpenAI Codex. The collection acknowledges research assistance from OpenAI Codex and Anthropic Claude Code. See [credits and scope](SOURCES.md) for the mathematical and formal dependencies. This work makes no priority claim and has not been externally peer reviewed.

## How to cite

[Download BibTeX](CITATION.bib). Please also cite Pasten and the OpenAI arithmetic input.

```bibtex
@misc{smith2026erdosulam,
  author       = {Evan Sinclair Smith},
  title        = {The {Erd\H{o}s--Ulam} rational distance problem},
  year         = {2026},
  howpublished = {Solved Conjectures},
  url          = {https://github.com/evnsnclr/solved-conjectures/tree/main/results/erdos-ulam},
  note         = {Verified corollary, with a {Lean} proof of nonexistence in the plane}
}
```
