# Sources and credit

## The exact question

* P. Erdős, [*Problems and results on number theoretic properties of consecutive integers and related questions*](https://users.renyi.hu/~p_erdos/1976-39.pdf#page=7), Congr. Numer. XVI (1976), 25–44, **p. 31**. The unnumbered display compares $u_{k+2}^{(2)}-u_k^{(2)}$ with $(u_k^{(2)})^c$ for a positive $c$. The inequality is strict. The proof here supplies one exponent for every index.
* [Erdős Problems #364](https://www.erdosproblems.com/364) distinguishes the polynomial question in the commentary from the question about three consecutive integers. See also P. Erdős and R. L. Graham, [*Old and new problems and results in combinatorial number theory*](https://mathweb.ucsd.edu/~ronspubs/80_11_number_theory.pdf#page=64), Monographie 28 (1980), **p. 68**, after (3). The consecutive-integer question remains outside this result.
* Formal Conjectures, [problem 364, lines 45–48](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/364.lean#L45-L48) and [definitions, lines 26–59](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjecturesForMathlib/Data/Nat/Full.lean#L26-L59). Our [literal extract](../scripts/Literal.lean) makes the type a definition and adds two controls. The [independent formulation](../lean/GapReference.lean) expresses the claim using positive triples and ordinary divisibility. The proof imports no open-problem declaration.

## The arithmetic input

The direct proof and the moving-quartic argument both use OpenAI's formal library at [revision 0a7d702b](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean). The exact Lean theorem, its hypotheses and the files used by the compiler are available here.

| Item | Location |
|---|---|
| Proof of `LinearForms.uniformFormsBound` | [Bounds.lean, lines 23–25](../lean/OAI/NumberTheory/Vojta/Unbounded/LinearForms/Bounds.lean#L23-L25) |
| Quantifier order, unimodular transformations, field loss and exceptional equation | [UniformBound.lean, lines 40–66](../lean/OAI/NumberTheory/Vojta/Unbounded/LinearForms/UniformBound.lean#L40-L66) |
| Definition of the degree | [JetCount/Degree.lean, lines 17–37](../lean/OAI/NumberTheory/Vojta/Unbounded/LinearForms/JetCount/Degree.lean#L17-L37) |
| Local losses and height | [LocalLoss.lean, lines 17–31](../lean/OAI/NumberTheory/Vojta/Unbounded/LinearForms/LocalLoss.lean#L17-L31) and [HeightBounds.lean, lines 24–27](../lean/OAI/NumberTheory/ABC/HeightBounds.lean#L24-L27) |
| Place normalization and product formula | [NF.lean, lines 28–40](../lean/OAI/NumberTheory/Transcendence/Arith/Gauge/NF.lean#L28-L40) and [NFLaws.lean, line 61](../lean/OAI/NumberTheory/Transcendence/Arith/Gauge/NFLaws.lean#L61) |
| Projective radical, finite support and field term | [ProjectiveRadical.lean](../lean/OAI/NumberTheory/Vojta/Unbounded/ProjectiveRadical.lean#L11-L21), [RadicalProperties.lean](../lean/OAI/NumberTheory/Vojta/Unbounded/RadicalProperties.lean#L69-L100) and [FieldTerms.lean](../lean/OAI/NumberTheory/Vojta/Unbounded/FieldTerms.lean#L13-L16) |

The implementation includes the proof of this input through the Witt-polynomial bound, probe-plan savings and finite obstruction. The [source inventory](../lean/closure.json) records Git blobs and SHA-256 digests for its 646 OpenAI imports. The printed [*The abc conjecture*](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-abc-conjecture-December-11-2026/paper.pdf), Theorem B, p. 2, discusses moving forms more generally. Page 3 of [our note](../results/erdos-364-strong/PowerfulGaps.pdf) derives the required split integral family directly from the Lean input with a constant uniform in both shifts. The full manuscript is outside the verification scope.

## Earlier bounds and contributions

A. Granville, [*ABC allows us to count squarefrees*](https://dms.umontreal.ca/~andrew/PDF/polysq3.pdf), Corollary 1, p. 995 and Theorem 7, p. 996, obtained conditional divergence of two-step gaps and a radical bound for a fixed polynomial. Its constant can depend on that polynomial. T. H. Chan, [*Arithmetic Progressions Among Powerful Numbers*](https://cs.uwaterloo.ca/journals/JIS/VOL26/Chan/chan33.pdf#page=3), Theorem 7, p. 3, treats equal spacings under abc. The two shifts here may vary independently.

[Left to Solve](https://lefttosolve.com/p/Erdos364.erdos_364.variants.strong) records earlier reductions and [dated notes](https://lefttosolve.com/p/Erdos364.erdos_364.variants.strong/agent.txt). Relevant antecedents include the following.

* [@0thomas, PR 163947](https://github.com/lefttosolve2/open-math-agents/pull/163947) isolated the approach through polynomial control away from finitely many rational gap ratios. The proof here obtains the control and handles all remaining ratios using the two applications of the linear forms theorem.
* [@Alewawa, PR 8658](https://github.com/lefttosolve2/open-math-agents/pull/8658) used differences of square roots. Other reductions include [@dk8827](https://github.com/lefttosolve2/open-math-agents/pull/4717), [@wispiANt](https://github.com/lefttosolve2/open-math-agents/pull/41186) and [@mucoucah](https://github.com/lefttosolve2/open-math-agents/pull/105643). Their proof terms are not imported.
* The public notes record the eventual-to-global observation of @aptimass, the span-242 example reported by @0thomas and @lastguru-net, and @0thomas’s simple-prime equivalence and simultaneous approximation construction on 12 December 2026. See [GapSimple](../lean/GapSimple.lean), [GapWitness](../lean/GapWitness.lean) and p. 4 of the note for the respective uses.

## Attribution and review

Evan Smith selected the question, directed the project and authorized this release. OpenAI Codex carried out the proof search, formalization, computational checks and drafting. Ten AI agents worked on separate assignments, including an adversarial assessment. Those reviews were internal. OpenAI is responsible for the deep linear forms theorem. This repository makes no claim to an independent proof of the underlying general theorem, to historical priority or to external peer review.

The organization of the proof, status table and verification notes was inspired by [Cinna Davis’s solved-conjectures repository](https://github.com/1337isnot1337/solved-conjectures). See [NOTICE](../NOTICE) for the source and licensing information.
