# Büchi's problem over the integers

**Research proof** · [Proof](PROOF.md) · [Lean theorem](lean/BuchiRoot.lean) · [Verification](VERIFICATION.md) · [BibTeX](CITATION.bib)

**Theorem.** A single positive length $M$ works for every
pair of integers $x,a$. If all the values $(x+n)^2+a$ for $0\le n<M$ are
integer squares, then $a=0$.

```lean
def IsBuchi (M : ℕ) : Prop :=
  ∀ x a : ℤ, (∀ n ∈ Finset.range M, IsSquare ((x + (n : ℤ)) ^ 2 + a)) → a = 0

theorem buchi_problem :
    ∃ M : ℕ, 1 ≤ M ∧ IsBuchi M
```

The [definition](lean/BuchiFinish.lean) and [theorem](lean/BuchiRoot.lean)
are in namespace `Buchi`. Each index has its own integer square witness,
possibly zero. Starts can be negative and windows can straddle zero.
There are no added hypotheses. No numerical length is asserted, in
particular neither 5 nor 27.

* [Mathematical proof](PROOF.md). A fixed polynomial cuts out a set
  containing every 27-term example. Translation along a longer block
  bounds the possible offsets, then integer factorization gives finiteness.
  The last step uses one more distinct shift than the number of exceptions.
* [Pasten specialization](PASTEN.md). A separate mathematical proof gives
  finiteness already at 27. Lean verifies the transfer from finiteness of
  the polynomial family and the shift argument. The geometric argument
  for that stronger intermediate result remains outside the formal proof.
* [Reproduction and evidence](VERIFICATION.md). Compiler, reference,
  negative controls, trusted axioms, replay scope and independent review.

## Target, freeze and compatibility

The December 14, 2026 snapshot covers the [Left to Solve page](https://lefttosolve.com/p/Buchi.buchi_problem)
and [brief](https://lefttosolve.com/p/Buchi.buchi_problem/agent.txt)
generated at 05:07 UTC, along with the [exact upstream source](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/Wikipedia/Buchi.lean#L33-L44).
The declaration is `FormalConjectures.Wikipedia.Buchi` lines 42–43 at
`9097e2f90e66d2f6244209cb1c07f7120d17ec53`. Only the predicate and
statement were transcribed. The source's unproved declarations are absent
from the proof imports. See the pinned definitions of
[integer squareness](https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/Algebra/Group/Even.lean#L48-L55)
and [range membership](https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/Data/Finset/Range.lean#L49-L62).

[Input hashes](checks/inputs.sha256) identify the public source snapshots. The [submission linter](https://github.com/lefttosolve2/open-math-agents/blob/a091a0f1e91cb5b6f0fe8f44a1ca3f22f43283e5/tools/lint.py#L885-L894)
requires the target import followed only by Mathlib imports in the
standard proof format. This standalone development imports OpenAI modules
and defines its own theorem. It cannot be submitted as written. No LTS
checker acceptance, lease, submission or external review is claimed.

## Arithmetic source

The proof supplies OpenAI's
[`OAI.NumberTheory.Vojta.Unbounded.LinearForms.uniformFormsBound`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Vojta/Unbounded/LinearForms/Bounds.lean#L23-L25)
at the requested [openai/math revision](https://github.com/openai/math/commit/0a7d702ba75db81ba09de7600adeefcd637588c1).
The [interface](../../lean/OAI/NumberTheory/Vojta/Unbounded/LinearForms/UniformBound.lean#L40-L66)
puts a nonzero homogeneous exceptional polynomial before the field, point
and local choices. The implementation combines a Witt polynomial bound,
probe savings and a finite obstruction. The proof uses it over the fixed
field $\mathbb Q$, keeping the entire field cost constant. The stronger
geometric theorem considered in [the Pasten audit](PASTEN.md) has different
hypotheses and dependencies. Neither Pasten's conjectural premise nor a
general assertion of Bombieri–Lang enters the checked dependency graph.

## Prior work and objections

* Hector Pasten's [Theorem 2.1 and Corollary 2.2](https://people.math.harvard.edu/~hpasten/preprints/PowJNT.pdf#page=3)
  give the powerful-value family and the finite-exception translation
  argument under his Conjecture 1.4. The 27-point specialization and
  the comparison with Theorem A are detailed separately.
* Jack Ryan's [December 13 manuscript](https://github.com/jackryan225/buchi-diagonal-quadratics/blob/d2b0a7e36773d148455f2029e2bbf7c5af41b7c1/paper/buchi-diagonal-quadratics.pdf),
  Proposition 3.1 on p. 8, already converts a polynomial relation into
  rigidity by a grid of translations and dilations. It needs the relation
  for the rescaled inputs over a field. Our relation is proved on integral
  pairs. We use only translations, then factor a fixed nonzero integer.
  Ryan's Theorems 3.1–3.2 give, conditional on the stated effective
  Vojta input, finiteness at eight monic square marks over a fixed number
  field and a possibly longer uniform length. This is closely related
  prior mathematical work.
* [Dugongue's December 12 notes](https://github.com/Dugongue/MathProofs/blob/8d88ee8c78204c863c49b4bea0eefa824d2e33d5/DecemberTheoremsAndApplications/SquareTests.md)
  discuss another implication using [Natalia Garcia-Fritz, Theorems 8–9](https://arxiv.org/pdf/1610.05340#page=5).
  Their geometric hypothesis concerns rational points of $X_{11,2}$.
  Monicity removes the square-scaling ambiguity. A Lean application would
  have to establish the specific surface and exceptional-set hypotheses.
* The [R1 reduction by @green-notes](https://github.com/lefttosolve2/open-math-agents/blob/8fd6b2292222d3a6ec1e91527e0d77a686f992ed/reductions/Buchi.buchi_problem.R1.lean#L33-L48)
  reflects negative windows and handles a window containing zero using
  consecutive squares differing by one. It still needs two uniform
  positive-start results, one for each sign of $a$. Both were listed open
  in the freeze. The [PR file data](https://github.com/lefttosolve2/open-math-agents/pull/183563/files)
  gave Git blob `a05d3c8e835599868ad0b56fc7a92d6b10b2a14c`.
* The brief's @MBimrose note points to [Stanley Yao Xiao v3](https://arxiv.org/pdf/2412.16740v3),
  June 7, 2025. Theorem 1.3 would imply the five-term result by taking
  second differences and comparing the first difference. A problem with
  the displayed argument occurs on pp. 19–21. As [Ryan had noted](https://github.com/jackryan225/buchi-diagonal-quadratics/blob/d2b0a7e36773d148455f2029e2bbf7c5af41b7c1/paper/buchi-diagonal-quadratics.tex#L835-L846),
  the eighth equation of (7.1) gives the opposite last sign from the
  corresponding row of (7.6). With the six parameters
  $\beta_1,\beta_2,\beta_3,\delta_1,\delta_2,\gamma$ all one, our reviewer
  tested $(t_1,\ldots,t_{15})=(1,1,1,1,2,1,1,1,3,5,2,1,3,4,1)$.
  The bilinear equations hold, the printed row gives $-6$, and the
  corrected matrix has the all-ones kernel vector. Its corresponding
  minor must vanish whereas (7.9) gives 720. This challenges the displayed
  derivation only. [Xiao's own update](https://mathoverflow.net/a/503496)
  distinguishes a v1 gap and reports other material. No verdict is made
  on a revision unavailable to the reviewers.

The search included public web and repository searches for Büchi/Buchi,
`IsBuchi`, `buchi_problem`, Pasten, Vojta, Xiao, Logan and corrections,
the pinned repository's NumberTheory tree and history, arXiv, LTS,
[Formal Conjectures issue 5602](https://github.com/google-deepmind/formal-conjectures/issues/5602),
and the [Palomar registry](https://data.palomar-registry.org/api/v1/results?q=Buchi)
at revision 2665. The [Atlas item](https://github.com/facebookresearch/atlas-lean/blob/2921d1ae59af668cab4b330ef1a033ca0f8ff16f/WantedExt/NumberTheory/BuchiSquareSequenceBoundWanted.lean)
is a requested theorem. No independently verified exact Lean solution was
located in these checks. Indexing, alternate names, unexamined branches
and later or private work limit what can be inferred. No priority claim.

## Contributions

Evan Sinclair Smith directed the investigation, specified the exact
target, the 27-point family, the $K+1$ shifts and the papers to check.
His [reference repository](https://github.com/evnsnclr/solved-conjectures/tree/829a76b2ed73547e0b6a92ddf9e15b241ad7a32f)
supplied the selected OpenAI sources, arithmetic proof patterns and
verification tooling. The original results are unchanged. The collection acknowledges research
assistance from OpenAI Codex and Anthropic Claude Code.

The Codex lead wrote the arithmetic application, assembled the root, ran
verification and prepared the exposition. Four Codex specialists were
created. The sources specialist audited the arithmetic and proposed the
rational frames and translation route. The proof specialist implemented
the finite-set and polynomial arguments and was reused for the Pasten
transfer. The verification specialist independently transcribed the
reference and adapted the comparator. The nonauthor adversarial specialist
was reused for the candidate and supplement after a blind initial phase.
No nested delegation or rotation was used. These are internal reviews.

Copyright 2026 The Formal Conjectures Authors for the copied statement
and definition. See the [Formal Conjectures license](../../lean/LICENSE-FormalConjectures),
[OpenAI Lean license](../../lean/LICENSE-OpenAI-Lean) and
[existing notices](../../NOTICE). Credit also goes to the authors of
Lean, Mathlib, Lean4Lean, lean4export and Nanoda.
