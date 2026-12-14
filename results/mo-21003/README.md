# MO 21003 · Polynomial bijections over the rationals

**No such polynomial exists.** The Lean 4.34.1 proof rules out every polynomial over ℚ, with no degree, smoothness or generic-genus restriction.

```lean
theorem MO21003.no_pairing :
    ¬ (∃ f : MvPolynomial (Fin 2) ℚ,
      Function.Bijective (fun xy : ℚ × ℚ => MvPolynomial.eval ![xy.1, xy.2] f))

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_21003.main) :=
  MO21003.no_pairing
```

[Proof](PROOF.md) · [Seven-page PDF](proof/Proof.pdf) · [Local theorem](curve/NoPairing.lean) · [Exact wrapper](curve/ExactRoot.lean) · [Statement and sources](Sources.md) · [Verification guide](VERIFY.md)

## How the proof fits together

A bijection would give dense rational points on a fourth-power base change of the pencil. A rational-function inverse on this cover would descend by two squarings, forcing its coordinates to have difference both zero and one by injectivity on two parallel diagonals. Hilbert sampling turns this absence of a rational lift into density. Genus zero and degree-two projections contradict rigidity of the generic fibre. The remaining genus-one case yields a second point by a [residual construction](curve/Residual.md).

In higher genus, Riemann–Roch and the trace pairing give two low-degree polynomials satisfying strict valuation estimates at infinity. The [specialization argument](curve/StrictInfinity.lean) keeps them fixed across both branch fibres. They give three regular canonical forms with two independent ratios on a smooth projective surface. Thus it has general type. The [proved Bombieri–Lang inputs](ClosedBL.lean) contradict density.

The decisive composition proves [`AdjointExistence`](curve/NoPairing.lean), uses it to construct the [geometric witness](curve/AdjointExistence.lean) and applies the [unconditional arithmetic constraints](Standalone.lean). There is no `BoundedPencilSections` premise. The unrestricted bounded-section theorem is unnecessary for this question.

## Prior work and scope

[Z.H. asked the question](https://mathoverflow.net/q/21003) in 2010. Giulio Bresciani proved the negative answer under weak Bombieri–Lang for surfaces in [arXiv v3, Theorem C](https://arxiv.org/pdf/2101.01090v3#page=2), published as [Theorem B](https://preprint.press.jhu.edu/ajm/sites/default/files/AJM-bresciani-FINAL.pdf#page=2) in [*American Journal of Mathematics*](https://doi.org/10.1353/ajm.2025.a961346). His argument completes [Terence Tao’s proposal](https://terrytao.wordpress.com/2019/06/08/ruling-out-polynomial-bijections-over-the-rationals-via-bombieri-lang/). He credits Will Sawin for genera zero and one and Hector Pasten for base changes in some higher-genus families.

The exact statement comes from [@keiichisince1986-bot](https://github.com/lefttosolve2/open-math-agents/pull/15766). Earlier Lean statements include [@b-mehta’s Formal Conjectures entry](https://github.com/google-deepmind/formal-conjectures/pull/124) using inputs indexed by `Fin 2` and [@mgv27’s equivalent formulation](https://github.com/lefttosolve2/open-math-agents/pull/6356). Levent Alpöge’s [public archive](https://alpo.ge/statements_only.tar.gz) includes the [universal negation](https://github.com/artuskg/serious-integers-public/blob/b33710ac453c3947fd28f4c638619983c1bc6144/statements_only/statements_only/FueterPolyaConjecture.lean#L37-L38) with a [placeholder proof](https://github.com/artuskg/serious-integers-public/blob/b33710ac453c3947fd28f4c638619983c1bc6144/statements_only/statements_only/FueterPolyaConjecture.lean#L272-L282).

Our obstruction to a rational section was inspired by the two-row argument in Artus KG’s Serious Integers [W12](https://github.com/artuskg/serious-integers-public/blob/b33710ac453c3947fd28f4c638619983c1bc6144/attacks/lean_direct/DirectArrow_W12_FueterPolya_4of5_And_ShearReduction.lean#L283-L346). The [Lean proof](Descent.lean) now evaluates polynomials in a ring of germs and compares the diagonals $(x,x)$ and $(x,x+1)$ using one lemma for both parameters. The project’s [Wave 18](https://github.com/artuskg/serious-integers-public/blob/b33710ac453c3947fd28f4c638619983c1bc6144/attacks/wave-18/astra_w18_granville_stark_fueter_polyval_and_moduli.md#L62-L73) gives the bounded-fibre argument on paper. [Wave 20](https://github.com/artuskg/serious-integers-public/blob/b33710ac453c3947fd28f4c638619983c1bc6144/attacks/wave-20/astra63_w20_trusted_imports_11file_szpiro_height_serre_skolem.md#L215-L250) already draws the rational nonexistence conclusion from [OpenAI’s Vojta results](https://github.com/artuskg/serious-integers-public/blob/b33710ac453c3947fd28f4c638619983c1bc6144/attacks/wave-20/astra63_w20_trusted_imports_11file_szpiro_height_serre_skolem.md#L31-L34) and Bresciani’s theorem.

Our contribution is a Lean proof specialized to fibre bound one. It combines [OpenAI’s strong Bombieri–Lang theorem and geometric setup](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Vojta/Main.lean#L19-L118), Hilbert sampling and [Guanghao Li’s function-field Riemann–Roch development](https://github.com/vaca22/riemann-roch-function-fields/tree/dbca5beed1da77e2ecd1eec207d0451fa57e8aa6) with a direct fourth-power construction. It proves the exact negation without assuming a section theorem. We make no priority claim.


## Verification and review

We rebuilt 8,908 Mathlib and supporting modules and all 1,372 project and dependency modules on Lean 4.34.1. The [trust-zero kernel replay](evidence/kernel.txt) and [Nanoda](evidence/checker.txt) checked all 160,139 declarations in the proof closure. The only axioms were `propext`, `Classical.choice` and `Quot.sound`. The [full type comparison](evidence/comparison.json) removed zero hypotheses and found zero differences among 5,792 shared declarations. The admitted question is absent from the proof closure. The compiler, its standard library and checker executables were preinstalled.

The [Lean theorem](curve/ExactRoot.lean) uses the type of the frozen statement. Its entire proof is built in [NoPairing](curve/NoPairing.lean) without importing the question. The [verification guide](VERIFY.md) covers the two kernels, the separate Mathlib reference and both negative controls.

Evan Sinclair Smith directed this work with OpenAI Codex. The collection also acknowledges research assistance from Anthropic Claude Code. A Codex reviewer who wrote no part of the proof or checker provided [internal mathematical review](REVIEW.md). The exposition incorporates the clarifications suggested there. No external peer review is claimed.

See [source notes](Sources.md), [Riemann–Roch dependencies](CurveSources.md) and [NOTICE](NOTICE) for attribution and licenses. The verification scripts build on the collection’s [Erdős–Ulam checks](../erdos-ulam/VERIFY.md). Please cite the underlying mathematical and formal results alongside this [BibTeX entry](CITATION.bib).

```bibtex
@misc{smith2026mo21003,
  author       = {Evan Sinclair Smith},
  title        = {No polynomial bijection from the rational plane to the rational line},
  year         = {2026},
  howpublished = {Lean formalization in Solved Conjectures},
  url          = {https://github.com/evnsnclr/solved-conjectures/tree/main/results/mo-21003}
}
```
