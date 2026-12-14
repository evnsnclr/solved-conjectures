# Sources and contributions

[Result](README.md) · [Proof](PROOF.md) · [Verification](REVIEW.md)

## The question and the implication

Leonidas Alaoglu and Paul Erdős, [*On highly composite and similar numbers*](https://users.renyi.hu/~p_erdos/1944-03.pdf#page=3), *Transactions of the American Mathematical Society* **56** (1944), 448–469, ask on p. 449 about different primes. On [p. 455](https://users.renyi.hu/~p_erdos/1944-03.pdf#page=9) they explain the connection with consecutive colossally abundant numbers. Here we prove only the rational prime-powers statement, with a real exponent as specified in [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/Wikipedia/ColossallyAbundantNumber.lean#L177-L185).

Jeffrey C. Lagarias, [*An Elementary Problem Equivalent to the Riemann Hypothesis*, v2, p. 5 and footnote 2](https://arxiv.org/pdf/math/0008177v2#page=5) (2001), records the four exponentials substitution and points to a direct argument for rational exponents. His wording omits distinctness. Without it, $p=q=2$ and $x=\log_2 3$ give a counterexample. [Waldschmidt, slide 21](https://webusers.imj-prg.fr/~michel.waldschmidt/articles/pdf/LegacyRamanujan2012VI.pdf#page=6) presents a related conjecture. If both powers are algebraic, the exponent must be rational.

## The transcendence input

[OpenAI’s manuscript, Corollary 1.3](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Schanuels-conjecture-December-11-2026/build/main.tex#L281-L290) and [the ordinary Lean theorem](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Exponential/FourExponentials.lean#L31-L34) supply the substantive input. We use the first conjunct over the rationals with arbitrary pairs of complex numbers. The later example for bases 2 and 3 would cover only that particular pair.

The application uses a selected build at `openai/math` revision `0a7d702ba75db81ba09de7600adeefcd637588c1`. The [module inventory](lean/selected.json) gives source digests, Git object IDs and imports for 800 unchanged modules. [JointFour](lean/AE/JointFour.lean) keeps the declaration on [lines 372–375 of JointPeriods](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Proofs/JointPeriods.lean#L372-L375) and the imports needed for it. [FourExponentials](lean/AE/FourExponentials.lean) changes the corresponding import. The assembly applies [the four exponentials step](lean/OAI/NumberTheory/Transcendence/MixedTate/Four.lean) to [the logarithm independence proof](lean/OAI/NumberTheory/Transcendence/Proofs/ExponentialAndLogarithmIndependence.lean).

[Andrew Sutherland’s checks](https://math.mit.edu/~drew/schanuel/#FourExponentials) concern the upstream challenge. The [external-proof discussion](https://github.com/lefttosolve2/open-math-agents/issues/273786) already identified the upstream match, including [PRabahy’s report](https://github.com/lefttosolve2/open-math-agents/issues/273786#issuecomment-7681658862). The evidence in this release comes from our own build of the specific application.

## Formal contributions

| Component | Source and change |
| --- | --- |
| Target | [Formal Conjectures, 9097e2f](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/Wikipedia/ColossallyAbundantNumber.lean#L181-L185). The theorem keeps the name and binders and supplies a proof. |
| Reduction R1 | [Michael Bisbjerg (LordMike), PR 13036](https://github.com/lefttosolve2/open-math-agents/pull/13036). [Reduction.lean](lean/AE/Reduction.lean) imports Mathlib and spells out the target in place of the FC type lookup. The proof body is unchanged. |
| H1 | [H1.lean](lean/AE/H1.lean) assigns OpenAI's ordinary theorem directly to R1.H1. |
| Primary H2 | [ppleskov, PR 24685](https://github.com/lefttosolve2/open-math-agents/pull/24685). [Original.lean](lean/AE/Original.lean) uses factorization and inversion. |
| Alternate H2 | [fluxxnexus, PR 32555](https://github.com/lefttosolve2/open-math-agents/pull/32555), with [hafidh561's import edit, PR 41446](https://github.com/lefttosolve2/open-math-agents/pull/41446). [Current.lean](lean/AE/Current.lean) uses the valuation on rational numbers. |
| Integration | Evan Sinclair Smith directed the application and verification with OpenAI Codex. The [primary](lean/AlaogluErdos.lean) and [alternate](lean/CurrentProof.lean) proofs combine R1 and H1 with the respective H2 proofs. |

Both H2 adaptations change the import and final theorem name and add attribution comments. [An earlier proposal by ahmeterdempmk](https://github.com/lefttosolve2/open-math-agents/pull/15331) also used valuations. Merge dates establish the history of these files, not priority for the mathematics. See [notices](NOTICE) and [the upstream LTS notice](lean/NOTICE-LTS).

The [BibTeX entry](CITATION.bib) cites this integration. Please credit the mathematical sources and formal contributors separately.
