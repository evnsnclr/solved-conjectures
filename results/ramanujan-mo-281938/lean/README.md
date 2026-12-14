# MO 281938 · Lean sources

[RamanujanMO.lean](RamanujanMO.lean) proves `OMA.S_mo_281938.main`.

```lean
∀ j : ℕ, ∃ p : ℕ, p.Prime ∧ Nat.nth IsSHC (j + 1) = p * Nat.nth IsSHC j
```

Here [IsSHC](MO/Definitions.lean) selects the largest maximizer of the
divisor count divided by a positive real power. The predicate includes
1. R1 proves infinitude before using the zero-based enumeration.

[H3](MO/H3.lean) transfers two putative simultaneous thresholds to the
[prime-powers theorem](AlaogluErdos.lean). The forced integer contradicts
irrationality. [R1](MO/R1.lean) already handles the rational case.
[Obstruction.lean](Obstruction.lean) separately proves that the stated
ratio property is equivalent to R1.H3, and to excluding simultaneous
thresholds at all positive real exponents. It uses just the structural
proofs and Mathlib, and is outside the root dependency graph.

## Rebuild and check

Use Lean 4.34.1, commit 5045d0056413266e57c625dcd7c365b10e377c52,
with Mathlib d13f23b723b8a846827a245b89c10fc7d3f11612 and its pinned
dependencies from [the lockfile](lake-manifest.json). The direct route
uses Python 3.11 or later and a POSIX shell. From this directory, set
PATH to the matching Lean toolchain and LEAN_PATH to only the compiled
Mathlib and package library directories. Use a fresh output directory.

```sh
shasum -a 256 -c SHA256SUMS
sh check.sh "$PWD/checked"
```

The first command is for the extracted archive. The second invokes
[rebuild.py](rebuild.py) on all 800 selected OpenAI files, with two workers
by default, then compiles the application and runs both trust-zero Lean
kernel replays. WORKERS and RESERVE_GB can tune the build. To use an
existing verified build of exactly that OpenAI graph, pass its directory
as a second argument to check.sh. It must contain OAI/ and no other
proof libraries. Verify its inputs and receipts separately. This option
does not check those receipts. The replays still include the entire
logical dependency closure of each selected theorem.

The included [Lake configuration](lakefile.toml) retains the parent
package name PrimePowers. For a fresh Lake checkout with dependency
access, the intended route is

```sh
lake exe cache get
lake build RamanujanMO Obstruction CheckRoot
mkdir main-check structural-check
lake env lean -j2 --run Replay.lean RamanujanMO OMA.S_mo_281938.main final main-check
lake env lean -j2 --run StructuralReplay.lean Obstruction MOObstruction.ratio_iff_noDouble final structural-check
```

The recorded local builds used direct Lean invocations. The Lake route
has not been exercised separately. A source checkout or trusted cache
for Mathlib and an installed toolchain are required. A separate offline
certificate supports an independent check without Lean.

[CheckRoot.lean](CheckRoot.lean) checks eight type or definition equalities
by reflexivity, prints the statement, and audits eight declarations for
axioms. The three permitted axioms are `propext`, `Classical.choice` and
`Quot.sound`. Named but unused binders in the copied propositions may
produce linter warnings. Require `kernel_success` and the final
`audit_success` in each replay, plus normal exit. Inventories contain local
file paths and should be kept private.

[Reference.lean](Reference.lean) uses a distinct predicate namespace
for direct comparison. [ExactReference.lean](ExactReference.lean) instead
uses the original predicate name. It defines the reference propositions
and mutation controls for a separate export. Load it in isolation. Do
not import it with the proof or the other reference. Neither reference
asserts the problem or any control. The proof imports neither reference.

## Sources and modifications

* [Carlos's question](https://mathoverflow.net/questions/281938) concerns
  the assertion in [Ramanujan (1915)](https://doi.org/10.1112/plms/s2_14.1.347)
  §36. The direction of ties is in §32. The floor is in §33, and
  equations (195)–(196) are in §34. The article ends on p. 409.
  Some historical headers preserve the earlier inaccurate locators.
* The [Left to Solve snapshot](https://github.com/lefttosolve2/open-math-agents/tree/efd9f219734fd1719e0741ccba32058836d4cb1f)
  supplies [@Dugongue's statement](https://github.com/lefttosolve2/open-math-agents/pull/7994),
  @julianibarz's [R1](https://github.com/lefttosolve2/open-math-agents/pull/89163),
  [H1](https://github.com/lefttosolve2/open-math-agents/pull/89169) and
  [H2](https://github.com/lefttosolve2/open-math-agents/pull/89202).
  R1 cites the OEIS reduction file for rational rigidity.
  [PR 33999](https://github.com/lefttosolve2/open-math-agents/pull/33999)
  identifies @Gallium71 as its contributor.
  The placeholder is removed. R1 imports the predicate and spells out the
  target. H1 and H2 import that reduction and have distinct names. H1 uses
  the 4.34.1 spelling prod_le_prod₀ in two places.
* The private Alaoglu–Erdős project supplies the primary rational-powers
  theorem and its complete selected source graph. [@LordMike](https://github.com/lefttosolve2/open-math-agents/pull/13036)
  contributed the reduction and [@ppleskov](https://github.com/lefttosolve2/open-math-agents/pull/24685)
  its arithmetic step. Its header uses the [Formal Conjectures target](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/Wikipedia/ColossallyAbundantNumber.lean#L177-L185)
  by the Formal Conjectures Authors. AE/Current.lean preserves the unused
  variant by [@fluxxnexus](https://github.com/lefttosolve2/open-math-agents/pull/32555)
  with [@hafidh561's import adjustment](https://github.com/lefttosolve2/open-math-agents/pull/41446).
* [OpenAI](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean)
  supplied the ordinary complex four exponentials proof. The 800 OAI files
  are unchanged, with Git IDs and SHA-256 in [selected.json](selected.json).
  AE/JointFour.lean retains JointPeriods.lean lines 372–375 with their needed
  imports. AE/FourExponentials.lean imports this selection and retains the
  ordinary theorem. Its special example about 2 and 3 is unused.
* Evan Sinclair Smith directed this Codex investigation. The new
  work includes H3, root composition, the converse and verification.
  The replay drivers adapt his [Erdős 364 checker](https://github.com/evnsnclr/solved-conjectures/tree/33d4a5131ef52f60a8e6c847c98292bc5daff7c4)
  via the private Alaoglu–Erdős driver. The bundled licenses and NOTICE
  apply to the respective sources.

Left to Solve uses a different toolchain and restricts extra imports.
These files provide standalone verification. No submission, public acceptance,
independent human review or priority is claimed.
