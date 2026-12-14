# Ramanujan prime ratios · OEIS A000705

Lean 4.34.1 source bundle. The exact theorem is
[`OMA.S_oeis_a000705.main`](RamanujanOEIS.lean). Take **all** positive
integers maximizing the divisor count divided by the integer to a positive
real power, for at least one such power. If two such integers satisfy
$m<n$ and no qualifying integer lies strictly between them, then
$n=pm$ for a natural prime $p$. The two initial exponents may differ.

## The proof in brief

[The reduction](OEIS/Reduction.lean) obtains a shared positive exponent
by comparing the endpoint scores on the log scale. [H1](OEIS/H1.lean)
compares multiplication and division by primes. A changed valuation must
increase or decrease by one. A single changed prime gives the required
ratio. Two or more would give distinct primes $p,q$ and integers $a,b\ge1$
with $p^t=1+1/a$ and $q^t=1+1/b$.

[H2](Threshold.lean) forms both witnesses in the rationals before casting
to the reals. [Alaoglu–Erdős](AlaogluErdos.lean) gives an integer witness
for $t$. The separate hypothesis $t>0$ gives $t\ge1$. Hence
$2\le p\le p^t\le2$ and likewise $q=2$, a contradiction. This includes
positive rational exponents and the endpoint $t=1$. The root is the literal
application of R1 to H1 and H2.

[Domain](OEIS/Domain.lean) proves the change of convention to both
arguments greater than one. [Existence](OEIS/Existence.lean) constructs
a maximum at every positive parameter and proves infinitude.
[Sequence](Sequence.lean) starts the products with 1 at index zero and the
multipliers with 2 at index one. [Prefix](Prefix.lean) establishes existence,
uniqueness and primality from the product description alone.
[Historical](Historical.lean) proves set equality with the largest-maximizer
convention *after* H2. It explicitly exhibits a witness where the two
rules differ. [Intervals](Intervals.lean) and [Events](Events.lean) establish
the endpoint conventions and strictly decreasing exhaustive enumeration
of the prime thresholds. No MO ratio or equivalence is assumed.

## Rebuild and replay offline

Use Python 3.11 or later, the Lean 4.34.1 release on PATH, and a local
checkout of the Mathlib revision in [lake-manifest.json](lake-manifest.json),
including its matching dependencies and compiled cache in `.lake/`.
Use the ordinary Lean binary from that release or a correctly configured
elan toolchain. Work in this source directory and choose a **fresh** output
path outside it.

```sh
python3 -IB reproduce.py --mathlib /path/to/mathlib4 --out ../oeis-result --workers 2
```

The driver uses only the supplied Mathlib paths, the project objects it
creates and the standard Lean installation. It runs [rebuild.py](rebuild.py)
for all 800 selected OpenAI modules, then checks the application, 27
distinct axiom reports, reference equalities and the 19-target suite from
an empty kernel at trust zero. Inspect `pass.json`, `native.log`,
`kernel/declarations.tsv` and `kernel/modules.tsv` in the output. Warnings
about unused names on copied universal premises are expected.

For reuse of a previous successful 800-module build, append
`--graph /path/to/oeis-result/openai`. This validates the graph receipts
and 4,000 files before the application build and empty-kernel replay.
It saves recompilation of that graph. `--inspect` performs input checks only.
A hash check alone never establishes the theorem.

The [Lake file](lakefile.toml) describes the build with the upstream
project name retained for consistency with the manifest. Its exact root
target is `RamanujanOEIS` and its extended target is `Events`. The offline
driver gives the explicit checks. In a configured environment, the
underlying kernel invocation with the built application and graph on
LEAN_PATH is

```sh
mkdir ../replay-out
lean -j2 --run checks/ReplaySuite.lean Events OMA.S_oeis_a000705.main suite ../replay-out
```

Use `RamanujanOEIS OMA.S_oeis_a000705.main final` to check just the root
in a different fresh output directory. The separately packaged Nanoda
certificate can be checked without Lean or Mathlib. See [credits](CREDITS.md).
These local results carry no external submission, acceptance or priority claim.
