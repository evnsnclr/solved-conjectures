# Review of the Erdős–Ulam proof

[Result](README.md) · [Proof](PROOF.md) · [Verification and run evidence](VERIFY.md) · [Credits](SOURCES.md)

**14 December 2026.** A Codex specialist who did not write the proof challenged the source mapping, mathematics, theorem and recorded machine checks. This was internal review. The investigation reused four specialist agents under one continuing lead. The source, proof and formal specialists all contributed proof material. Their feedback is author feedback.

## Mathematical review

The initial assignment was blind to the other specialists' reports. It covered the original statement, the two proposed routes and the arithmetic interfaces. The later assignments were unblinded and used the same reviewer. The reviewer examined the paper, proof sources, selected imported statements, the Lean and Nanoda outputs, revisions and run records. The reviewer did not independently rebuild the entire library or rerun the kernels.

* **Number field.** An integer abc statement alone would leave a gap. [The actual deduction](lean/Ulam.lean#L31-L49) quantifies over number fields. Its exceptional polynomial has already been eliminated in the three-term case. The normalized points belong to one fixed field, so the field cost is constant.
* **Normalization.** The [paper](PROOF.md) defines the absolute height and radical explicitly. The local proof uses the same field-degree divisor in both, counts each contributing prime once and keeps all estimates at the same prime ideal. It does not require conjugation to fix that prime.
* **Bad primes.** The reviewer asked for explicit denominator exclusions for both families of marked coordinates, since integrality at a split prime need not pass to the conjugate. The paper now states both exclusions. The formal proof includes them as well as the required polynomial coefficients and quotient.
* **Contact and growth.** Multiple marks can reduce to the same point. A prime of simultaneous contact is charged just once to the interpolating polynomial. In the other case the nonvanishing factor is a unit and the vanishing order is even. The reviewer checked the height coefficient, the constant-polynomial case, the omitted fibers, finiteness and the final invertible substitution.

## Statement and machine evidence

[Official](lean/Official.lean) imports the pinned question. [Standalone](lean/Standalone.lean) and [Reference](lean/Reference.lean) share a literal extraction of the predicate. The separate reference imports only Mathlib. It was not independently authored. The reviewer compared the extraction with the original Git blob, including the existential quantifier, dimension, ordinary Euclidean distance, rational cast and all pairs including the diagonal. The expanded reference was added so that the negative control for squared distances differs by the exponent alone.

For 4.34.1 the reviewer checked the original source inventory and the origins of all 567 reachable OpenAI modules, including 2,835 object components. For 4.33.1 the review covered the original target, the transformations across the six source builds, inherited modules, 3,297 successful object components and the corrected kernel replay API. The older and newer libraries have different proof terms. The reviewed Belyi statement was unchanged in source, while the exported type used different instance projections.

The reviewer reconciled the run IDs, command histories, hashes, exit statuses, checker configuration, printed declarations, comparison results and selected exported expressions. The [machine results](VERIFY.md) are the producer's runs with two distinct proof checkers. The later inventory comparison checks all declaration names and kinds in both proof exports against the Lean inventories.

The review found no unresolved blocker for the stated theorem. It does not establish that all upstream tools are free of bugs, that the entire imported library has been audited by hand, or that this is the first proof. No external peer review or problem-platform acceptance is claimed.
