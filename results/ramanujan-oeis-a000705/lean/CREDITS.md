# Sources and attribution

This is part of Evan Sinclair Smith's Ramanujan prime-ratio
investigation, with Codex assistance. The contribution here is assembling
and verifying the proofs, the all-real threshold step and the OEIS-specific
results. There is no priority claim. The original source headers and
licenses retain their historical wording.

* Srinivasa Ramanujan, [*Highly Composite Numbers*](https://doi.org/10.1112/plms/s2_14.1.347),
  1915, §§32–36, gave the largest-maximizer convention and asserted the ratio.
  Jean-Louis Nicolas [§3, manuscript pp. 17–20](https://wwwhomes.uni-bielefeld.de/achim/HCN/hcnHR.pdf#page=17)
  identifies the two-prime obstruction under the weak convention. The
  [OEIS multiplier entry](https://oeis.org/A000705) has offset 1, and
  [A002201](https://oeis.org/A002201) excludes 1 on both sides. The formal
  question includes 1 on both sides and retains every tie.
  The historical gloss in the copied statement comment conflates these rules.
* [Left to Solve project](https://github.com/lefttosolve2/open-math-agents/tree/efd9f219734fd1719e0741ccba32058836d4cb1f).
  The formal OEIS statement is by [@Dugongue](https://github.com/lefttosolve2/open-math-agents/pull/11841),
  whose header acknowledges Claude Code. The pinned declaration's body
  is replaced by a proof. [@Gallium71](https://github.com/lefttosolve2/open-math-agents/pull/33999)
  supplied R1. Its import is local and the final proposition is expanded
  explicitly. [@DPS0340](https://github.com/lefttosolve2/open-math-agents/pull/38644)
  supplied H1. Only its import and final declaration name change. The
  divisor calculation at a crossing also follows this decomposition.
  [@oneski's R3](https://github.com/lefttosolve2/open-math-agents/pull/171748)
  already contains the elementary ratio bound. No alternative H2 subtree
  enters the proof.
* [@julianibarz's local construction](https://github.com/lefttosolve2/open-math-agents/blob/efd9f219734fd1719e0741ccba32058836d4cb1f/proofs/mo-281938.R1.H1.lean)
  and [size argument](https://github.com/lefttosolve2/open-math-agents/blob/efd9f219734fd1719e0741ccba32058836d4cb1f/reductions/mo-281938.R1.lean)
  were adapted for the weak maximum, the literal OEIS domain and the floor
  computation. These uses require no theorem about ratios under the MO rule.
* [Formal Conjectures Authors](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/Wikipedia/ColossallyAbundantNumber.lean#L177-L185)
  supplied the two-prime statement. The [Alaoglu–Erdős proof](../../alaoglu-erdos/) uses
  [@LordMike's reduction](https://github.com/lefttosolve2/open-math-agents/pull/13036)
  with the endpoint expanded, [@ppleskov's original rational step](https://github.com/lefttosolve2/open-math-agents/pull/24685)
  with import and name adjusted, and OpenAI's ordinary complex
  four-exponentials theorem. Only this primary composition is needed.
* [OpenAI, openai/math](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean).
  All 800 selected files in OAI are unchanged. Their Git blob identifiers,
  SHA-256 digests and direct imports are listed in `selected.json`.
  AE/JointFour extracts lines 372–375 of Proofs/JointPeriods.lean with
  the needed imports. AE/FourExponentials changes that import and adds
  a credit comment. The required declaration is the ordinary theorem for
  two arbitrary pairs of complex numbers, linearly independent over the
  rationals in each pair. The specialization to bases 2 and 3 is unused.
* The application uses [Mathlib](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612).
  The dependency checker and export comparison adapt Evan Sinclair Smith's
  [existing verification scripts](https://github.com/evnsnclr/solved-conjectures/tree/33d4a5131ef52f60a8e6c847c98292bc5daff7c4)
  through the Alaoglu–Erdős investigation. The separate exported
  verification uses [lean4export](https://github.com/leanprover/lean4export/tree/076e8e57707e813375e8f9da8bf989799ace9680)
  and [Nanoda](https://github.com/ammkrn/nanoda_lib/tree/7aa17cf6d5aca6a298db935f5a317076db2d1e25).

See the accompanying upstream licenses and NOTICE-LTS. This document
describes the differences of convention explicitly because statement comments
about what was proved or open when written are not proof dependencies.
