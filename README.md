# Erdős 364 strong · A power gap across three powerful numbers

[Read the proof](results/erdos-364-strong/) · [Five-page PDF](results/erdos-364-strong/PowerfulGaps.pdf) · [Lean theorem](lean/GapStrong.lean) · [Verify](docs/verification.md) · [Release files](https://github.com/evnsnclr/erdos-364-strong/releases/tag/v1.0.0)

A positive integer is **powerful** if every prime dividing it also divides it to at least the second power. List these integers as $1=n_1<n_2=4<n_3=8<n_4=9<\cdots$.

**Theorem.** There exists a single real $c>0$ such that

$$
n_{k+2}-n_k>n_k^c\qquad\text{for every }k\ge 1.
$$

Equivalently, every three positive powerful numbers $x<y<z$ satisfy $z-x>x^c$ with the same exponent. The inequality is strict, with coefficient one and no exceptional indices. The proof gives existence of $c$ without a numerical value.

This is the polynomial question on [page 31 of Erdős (1976)](https://users.renyi.hu/~p_erdos/1976-39.pdf#page=7), formalized as [`Erdos364.erdos_364.variants.strong`](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/364.lean#L45-L48). The [headline question on Problem 364](https://www.erdosproblems.com/364) asks about three consecutive integers. The theorem implies that a powerful triple $n,n+1,n+2$ would have $n<2^{1/c}$. It leaves the existence of such triples open.

## Results

| Result | Lean 4 verification | Source |
|---|---|---|
| Strict two-step inequality at every index | ✅ Checked, with offline proof certificate | [GapStrong](lean/GapStrong.lean) |
| Positive triples using ordinary prime divisibility | ✅ Checked | [GapCertified](lean/GapCertified.lean) · [Definitions](lean/GapReference.lean) |
| Uniform estimate for the split moving quartic and second proof | ✅ Checked | [MovingClosed](lean/MovingClosed.lean) |
| Specified degree-dependent exponent beyond an unspecified threshold | ✅ Checked | [GapDegreeClosed](lean/GapDegreeClosed.lean) |
| Finite consequence for consecutive integers and upper restriction from a known triple | ✅ Checked | [GapSupplement](lean/GapSupplement.lean) |

The check marks refer to local Lean verification. The [verification record](results/erdos-364-strong/REVIEW.md) separates compilation, replay of proof terms, statement checks, mathematical review and the scope of the offline certificate.

## Why the bound is uniform

For a triple $n,n+a,n+b$ with $0<a<b$, apply [OpenAI’s linear forms theorem](lean/OAI/NumberTheory/Vojta/Unbounded/LinearForms/Bounds.lean#L23-L25) to one fixed system containing both shifts. It gives a polynomial bound except on the zero set of a fixed homogeneous polynomial.

The key is what happens **on that zero set**. Removing a power of the first variable leaves a nonzero binary form $F$ with $n\mid F(a,b)$. A nonzero value already bounds $n$ by a power of $b$ times a constant. A zero value confines $a/b$ to finitely many ratios. A second two-variable application handles each ratio, including the remaining exceptional directions. A finite maximum now gives one bound for every triple.

## Reproduction

* [Check the proof offline](docs/verification.md#offline-proof-check) with the [certificate](https://github.com/evnsnclr/erdos-364-strong/releases/download/v1.0.0/erdos-364-certificate.tar), Python, Rust and Zstandard. The archive contains proof terms, comparison data and source for the checker and its dependencies.
* [Build the Lean sources](docs/verification.md#lean-source-build) with Lean 4.34.1 and pinned Mathlib. [OneFile.lean](lean/OneFile.lean) collects the direct proof for readers who prefer a single file.
* [Inspect the source map and credit](docs/sources.md) or [cite this release](CITATION.cff). See the [release history](HISTORY.md) for the contents of each version.

Released by [Evan Smith](https://github.com/evnsnclr). OpenAI Codex developed the argument, formalization and verification code at his direction. The proof uses OpenAI’s formalized linear forms theorem. Earlier [Left to Solve contributions](https://lefttosolve.com/p/Erdos364.erdos_364.variants.strong) include the finite-ratio strategy, other reductions and examples. This is an unrefereed research release. No claim of priority or external acceptance is made.
