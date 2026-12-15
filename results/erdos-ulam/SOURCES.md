# Sources and credit

## The question and the contribution

The [Formal Conjectures Authors](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/Wikipedia/ErdosUlamProblem.lean#L40-L58) state the original problem in the positive direction. We use the exact revision identified by [Left to Solve](https://lefttosolve.com/p/ErdosUlamProblem.erdos_ulam_problem). The conclusion here is its negation, including equal pairs and an independent rational witness for each distance. The [complex formulation of Erdős #212](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/212.lean#L35-L36) tests distinct pairs. [The last two theorems](lean/Ulam.lean#L1056-L1071) cover both conventions. The direct import check concerns the Wikipedia module.

Evan Sinclair Smith directed the project. OpenAI Codex developed and verified the specialization, with one lead and four specialist agents. The source specialist also proved marked polynomial and good-prime lemmas. The proof specialist handled the geometry and common field. The formal specialist proved height bounds and finiteness. The lead combined the arguments, supplied the arithmetic specialization, prime sum, square estimate and final proofs, and ran the verification. The fourth specialist reviewed the work as a nonauthor. See the [review record](REVIEW.md). The collection also acknowledges Anthropic Claude Code for research assistance.

This entry is a **verified corollary**. It formalizes the connection between a known conditional implication and a deep arithmetic theorem. It makes no claim of priority for the conclusion, the implication, or the first formal proof. There is no claim of external peer review or acceptance by a problem platform.

## Earlier proofs

Two Lean proofs of the equivalent complex-plane statement appeared on GitHub on 13 December 2026 UTC, before this entry’s 14 December release.

* [Max Guillabert (CRX), *Erdős Problem 212, negative answer*](https://github.com/max-otc/crx-erdos-212/blob/40dddfdda7c8c79aacaaa7ab5bf20b5e92568da3/Solution.lean#L17-L19), `Erdos212.not_erdos_212`. Guillabert’s [five-point argument](https://github.com/max-otc/crx-erdos-212/blob/40dddfdda7c8c79aacaaa7ab5bf20b5e92568da3/DistanceArithmetic.lean#L91-L160) combines Pasten’s strategy with OpenAI’s joint radical bound and Belyi polynomial theorem.
* [An Xiru, *Erdős problem 212 in Lean 4*](https://github.com/dawncx0825/jsp-000196-erdos-212-lean/blob/fb16a5ccc159faad1444191414e7dc13c8e8871a/JSP196/Main.lean#L13-L19), `JSP196.erdos_212_neg`. Xiru uses OpenAI’s strong Bombieri–Lang theorem and credits [Peilin Liu, *Planar distances in finitely generated fields*, Theorem 1 and §1](https://github.com/peilinliu66-dev/number-theory-notes/blob/9a5d202c80bca172d41f5913a1bfb2f5827eee87/JSP-000196.md#L3-L48), for the six-point argument. Liu proves nowhere density when all distances belong to a fixed finitely generated real field.

The verification records in this entry cover our 47-point proof. We inspected the earlier sources without replaying their proof terms.

## Mathematical antecedents

* Hector Pasten, [*Definability of Frobenius orbits and a result on rational distance sets*](https://people.math.harvard.edu/~hpasten/preprints/DefUlam.pdf#page=20), especially Theorem 7.1 and Remark 3 on p. 20 and Theorem 8.1 on pp. 22–23. His conditional argument uses number-field abc to force algebraic degeneracy. We specialize to conjugate pairs and squares. Our count uses one fixed polynomial of bidegree at most (6,6), 47 marks and a common normalization for all primes. The proof uses the place-by-place definitions below and counts a prime only once, including when distinct marks meet modulo that prime.
* The normalization of rational-distance sets is credited to A. Kemnitz by József Solymosi and Frank de Zeeuw, [*On a question of Erdős and Ulam*, Lemma 3.4](https://arxiv.org/pdf/0806.3095v2#page=3). After fixing 0 and 1 we recover the complex coordinates and their conjugates in a single number field by two linear equations.
* Pasten credits Noam Elkies for the Belyi argument in §7. The polynomial existence theorem used here is [OpenAI's formal version](lean/extra/OAI/NumberTheory/Vojta/Unbounded/BelyiPolynomial.lean#L268-L273). [Our factorization](lean/Ulam.lean#L53-L83) descends the specified roots and computes the degree of the remaining factor.
* Earlier conditional approaches include [Tao's discussion](https://terrytao.wordpress.com/2014/12/20/the-erdos-ulam-problem-varieties-of-general-type-and-the-bombieri-lang-conjecture/) and [Shaffaf's argument](https://arxiv.org/abs/1501.00159) from Bombieri–Lang. [Mark Vladimir Prizmic, with Claude, v5](https://doi.org/10.5281/zenodo.24974526) includes a [conditional Lean reduction for #212](https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/2e188b775dc80add55f5d39039f460a8d831580a/lean/erdos212/Erdos212.lean#L128-L157).
* In the [Left to Solve discussion](https://lefttosolve.com/p/ErdosUlamProblem.erdos_ulam_problem), @irreg's December 4 split-prime correction distinguishes simultaneous contact with a marked point from contact in just one factor. This distinction also matters in our local estimate. The [positive reduction by @green-notes](https://github.com/lefttosolve2/open-math-agents/blob/ebf443378af386ff423c48668285c4db1be3f5bc/reductions/ErdosUlamProblem.erdos_ulam_problem.R1.lean#L9-L34), with subresults by [@longvvy](https://github.com/lefttosolve2/open-math-agents/pull/244906), goes in the other direction. These earlier approaches were consulted as background. The final proof imports none of their results.

## Arithmetic library

[OpenAI's release](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/README.md#L1-L11) credits an unnamed internal OpenAI model. The [abc manuscript](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-abc-conjecture-December-11-2026/build/main.tex) is background for the formal input. The proof terms use the following number-field chain.

| Input | Source |
| --- | --- |
| Linear forms with an explicit exceptional degree | [Bounds.lean, lines 23–25](../../lean/OAI/NumberTheory/Vojta/Unbounded/LinearForms/Bounds.lean#L23-L25) |
| Degree estimate applied at dimension two | [DegreeEstimate.lean](lean/extra/OAI/NumberTheory/Vojta/Unbounded/HigherAbc/DegreeEstimate.lean#L73) |
| Removal of the exceptional polynomial for triples | [ThreeTerms.lean](lean/extra/OAI/NumberTheory/Vojta/Unbounded/HigherAbc/ThreeTerms.lean#L15) |
| Quantifiers for the resulting inequality | [ExceptionalDegree.lean, lines 30–35](lean/extra/OAI/NumberTheory/Vojta/Unbounded/HigherAbc/ExceptionalDegree.lean#L30-L35) |
| Projective logarithmic height and radical divided by the field degree | [ProjectiveRadical.lean](../../lean/OAI/NumberTheory/Vojta/Unbounded/ProjectiveRadical.lean#L12-L22) |
| Application to the affine triple | [Ulam.lean, lines 31–49](lean/Ulam.lean#L31-L49), following [the upstream pattern](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Vojta/Unbounded/Four/ExceptionOfHeightBounds.lean#L17-L25) |

The specialization needs the inequality over the field determined by the points. The quantified theorem covers every number field, in particular every imaginary quadratic field. The implication uses no transfer from abc for integers and no presupposed theorem on higher-dimensional surfaces.

The [existing inventory](../../lean/closure.json) covers 646 files. The [additional inventory](lean/extra.json) covers 13 more at the same revision, with SHA-256 and Git blob IDs. The two builds use the original sources and an explicitly recorded compatibility transformation respectively. [NOTICE](NOTICE) records copyright, licenses and adaptations.
