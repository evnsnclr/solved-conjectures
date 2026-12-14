# Verification of the Szpiro proof

[Theorem](lean/Root.lean) · [Argument](PROOF.md) · [Recorded evidence](evidence.json) ·
[Nonauthor review](REVIEW.md) · [LTS checks](CORRESPONDENCE.md)

## Local results on 14 December 2026

**The standalone theorem passed both Lean kernel replay and Nanoda.** It uses
OpenAI’s proved abc theorem. All hypotheses are exactly those of the pinned target. The statement
module containing the original placeholder never enters the proof build.
The replay checker is unchanged.

| UTC run | What was tested | Observed result |
| --- | --- | --- |
| 06:33–06:43, abc01 | [OpenAI](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean) source closure for `OAI.NumberTheory.ABC.Main` | 507 modules built from checked Git blobs |
| 06:43–06:47, check01 | Six proof modules and three separate tests | Exact assignment, definitional equality and both negative controls passed |
| check01, kernel | Root and all required declarations, starting empty at trust level zero | 102,075 checked, no unexpected declarations |
| 06:44, r101 | [R1](https://github.com/lefttosolve2/open-math-agents/blob/2c7498d1b0883f7ed84e574669756e58e53cd50f/reductions/wp-szpiro-s-conjecture.R1.lean) with the proved root in scope | Semistable H1, additive H2 and their recombination elaborated |
| 06:45, substep01 | Nested hypotheses in the open [PR #199762](https://github.com/lefttosolve2/open-math-agents/pull/199762) | Coprimality from the local test and finite abc from OpenAI both elaborated |
| 06:47–06:49, external01 | Export of the single root and its dependencies | Nanoda checked 102,075 declarations with no errors |

All three axiom inventories for the root, its Lean replay and the exported
terms have exactly `propext`, `Classical.choice`, and `Quot.sound`. The
[project's audit](../../scripts/DependencyReplay.lean) traversed 100,900 names
from types and bodies and added 1,175 for structural support. It compared
the replayed declarations to the originals. The audit found no unsafe,
partial, unattributed or challenge declarations. Its `inspect` mode is
generic. The line about `uniformFormsBound` is a diagnostic inherited
from the Erdős project. [check.py](lean/check.py) checks the Szpiro-specific
dependencies, including the actual path

```text
OMA.S_wp_szpiro_s_conjecture.main
  → Szpiro.triple
  → _private.Triple.0.Szpiro.sum_bound
  → OAI.NumberTheory.ABC.abc.variants.lt_constant_mul
```

The last theorem has a body using `Rational.reduction` and
`finite_obstruction`. The closure contains 13,071 declarations from
477 contributing OAI modules. The larger build count includes imported
modules with no declarations needed in this particular proof. The 3,173
contributing modules include the six local proof modules. None of
`Reference`, `Compare`, `ConductorCheck` or the R1 probes contributes to it.
The only hits for whole words `admit`, `sorry` or `native_decide` in the
507 selected sources were ordinary English uses of “admit” in comments.
The dependency checks are what exclude an admission in the proof.

## How the target was matched

[Compare.lean](lean/Compare.lean) checks definitional equality against the
[Mathlib-only reference](lean/Reference.lean) and tests negative controls. It
rejects exponent seven in place of six and the additive prime power three
in place of two. This check passed on the first integrated build. The
[correspondence report](CORRESPONDENCE.md) describes the earlier fixture
that motivated checking definitional equality.

The export check uses the repository's unmodified
[term fingerprint code](../../scripts/terms.py). The first strict comparison,
`compare01`, **failed**. The reference stored the target as the value of a
proposition-valued definition. Lean factored a proof of
`Nat.AtLeastTwo (5 + 1)` out of its numeral 6 into
`OMA.S_wp_szpiro_s_conjecture.target._proof_1`. The actual theorem type uses
the inline instance. Separate environment dumps localized
this difference. The 26,068 declarations common to the streams agreed, but
the top-level fingerprints differed.

For `literal02`, [literal.sh](lean/literal.sh) verifies the pinned statement hash,
extracts the exact proposition $T$ without a proof and checks the extraction
against the detached reference. It keeps the original name and body of $N$.
It puts $T$ in **theorem type position** by proving only the identity
`True → T → T` in an isolated environment with Mathlib alone. This identity
has no use in the proof. The two extra binders are present only in the
reference for the existing checker's two-binder conclusion extraction.

In `compare02`, [export_compare.py](lean/export_compare.py) selects this reference
declaration for that extraction. It compares the resulting conclusion to the
**entire** type of the same exported root checked by Nanoda. There are no name
aliases, skipped proof constants, or changes to the proof stream. The
fingerprints retain constant names, de Bruijn indices, universes, terms and
bodies. As in the existing checker they ignore bound-variable labels, binder
hints and the nondependency flag on lets. At 06:54 UTC the type and all
26,068 reference dependencies matched, with no missing or changed declaration.
This includes $N$, the discriminant, the local predicates and the real power.
The reference stream has one additional declaration, the identity itself.
Equality of fingerprints relies on SHA-256 and the export representation.
It checks correspondence separately from the two kernel results.

The [compact evidence](evidence.json) records both comparisons, the actual
tool digests and extracts from the logs. The original raw run files are excluded. Fresh builds can have different binary hashes and timings.

## Provenance and trust limits

* The nine frozen source hashes are in [evidence.json](evidence.json).
  The scratch environment initially used a shared OAI build for development.
  The evidence runs use freshly built OAI objects, with separate output
  directories and read-only compiler and Mathlib caches.
* The compiler was Lean 4.34.1, commit
  `5045d0056413266e57c625dcd7c365b10e377c52`, on Apple Silicon macOS.
  The [Mathlib pin](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612)
  comes from OpenAI's Lean manifest. The 8,532 Git blobs checked against
  the nontruncated Mathlib tree matched local sources. This covered
  `Mathlib/**/*.lean`, `Mathlib.lean`, `lake-manifest.json` and `lean-toolchain`.
  Neither the compiler nor Mathlib and its packages were rebuilt from source
  in this run. This source check does not authenticate their cached objects.
* The second implementation used a local
  [lean4export](https://github.com/leanprover/lean4export/tree/076e8e57707e813375e8f9da8bf989799ace9680)
  binary and [Nanoda](https://github.com/ammkrn/nanoda_lib/tree/7aa17cf6d5aca6a298db935f5a317076db2d1e25).
  Those revisions come from the existing tool build records. Executable
  hashes are recorded, with no independent rebuild of these binaries here.
  The exporter, serialization, checker implementation, operating system and
  hardware remain trusted. The checks share a compiler and dependency inputs.
  For the proof stream, the only requested export was the root. The Nanoda printer
  hides proofs in its human-readable output, while the checker sees the terms.
* An internal agent who wrote none of the proof or checker reviewed the
  correspondence and mathematics. This is separate from the kernel checks.
  The conventional conductor comparison and global minimal-model existence
  are literature claims outside the formal theorem. See [Literature](SOURCES.md).

## Reproduction from source

Start at the root of the collection. The first command checks the files
against [SHA256SUMS](SHA256SUMS). The next commands copy the unchanged
drivers, Lean sources and three shared checker files into a temporary
directory with the same relative paths used for the recorded runs.
Keep the same shell for subsequent steps. These Bash commands assume
Python 3.11 or newer, recent Git with `--no-lazy-fetch`, the pinned `lean`
executable on PATH, the OpenAI Git objects locally available in `OAI_REPO`,
and the prebuilt pinned Mathlib directory in `MATHLIB` with its own packages
under `.lake/packages`. Set both `OAI_REPO` and `MATHLIB` to absolute paths.
The proof sources do not need a checkout of LTS.
The separate comparison steps use two public files from the [pinned LTS revision](https://github.com/lefttosolve2/open-math-agents/tree/2c7498d1b0883f7ed84e574669756e58e53cd50f).

```bash
set -euo pipefail
umask 077
(cd results/szpiro && shasum -a 256 -c SHA256SUMS)
RUN="$(mktemp -d "${TMPDIR:-/tmp}/szpiro.XXXXXX")"
RUN="$(cd "$RUN" && pwd -P)"
mkdir "$RUN"/{tmp,scripts,szpiro,inputs}
cp scripts/{config.json,terms.py,DependencyReplay.lean} "$RUN/scripts/"
cp results/szpiro/lean/*.{lean,py,sh} "$RUN/szpiro/"
cd "$RUN"
df -h .
uptime
lean --version
export TMPDIR="$RUN/tmp" LEAN_NUM_THREADS=1
export ML_PATH="$MATHLIB/.lake/build/lib/lean"
for pkg in "$MATHLIB"/.lake/packages/*; do
    if test -d "$pkg/.lake/build/lib/lean"; then
        ML_PATH="$ML_PATH:$pkg/.lake/build/lib/lean"
    fi
done
python3 -IB szpiro/upstream.py "$OAI_REPO" "$RUN/abc" --inventory
python3 -IB szpiro/upstream.py "$OAI_REPO" "$RUN/abc" --jobs 3 >"$RUN/abc.log" 2>&1
python3 -IB szpiro/check.py "$RUN/abc" "$RUN/proof" >"$RUN/proof.log" 2>&1
tail -n 5 "$RUN/proof.log"
```

[upstream.py](lean/upstream.py) walks imports beginning at the ClassicalABC
solution, extracts just those blobs using Git's batch reader, verifies their
object IDs and records SHA-256 hashes. A sparse checkout works if the
required objects are already local. The script never fetches a missing blob.
It uses one Lean thread per worker. The inventory digest is fixed in
[check.py](lean/check.py). The latter verifies the 507 build records, builds
the proof and tests in order, and requires a successful
`lean -j1 --run scripts/DependencyReplay.lean Root OMA.S_wp_szpiro_s_conjecture.main inspect OUTPUT`.
See `$RUN/proof/complete.json` for the result. A log prefix or a PID is
insufficient evidence of completion.

### LTS downloads

From the same run directory, fetch the two public inputs with a configured
GitHub CLI (`gh`), or place the files from the pinned revision at the two
paths below. The comparison
and reduction drivers verify the pinned hashes before using either file.

```bash
pin=2c7498d1b0883f7ed84e574669756e58e53cd50f
api=repos/lefttosolve2/open-math-agents/contents
gh api -H "Accept: application/vnd.github.raw+json" "$api/statements/wp-szpiro-s-conjecture.lean?ref=$pin" > inputs/wp-szpiro-s-conjecture.lean
gh api -H "Accept: application/vnd.github.raw+json" "$api/reductions/wp-szpiro-s-conjecture.R1.lean?ref=$pin" > inputs/wp-szpiro-s-conjecture.R1.lean
```

### Independent export checks

Use the following independent export checks with absolute executable paths in
`EXPORT` and `NANODA`. Build lean4export with **the same Lean compiler**.
The scripts also require `zstd` and `shasum`. No shell command in this recipe
requires write access to shared dependencies.

```bash
export EXPORT NANODA
bash szpiro/external.sh "$RUN/abc" "$RUN/proof" "$RUN/external"
bash szpiro/literal.sh inputs/wp-szpiro-s-conjecture.lean "$RUN/literal"
python3 -IB szpiro/export_compare.py "$RUN/literal" "$RUN/external" "$RUN/compare"
```

To test the original R1 obligations on the standalone toolchain, generate
a temporary module. The [generator](lean/r1.py) requires the pinned R1 hash,
replaces its statement import by Mathlib and the **proved** Root, then
appends the witnesses. The unchanged R1 proof emits deprecation warnings
on 4.34.1. Its type reference sees the actual completed theorem.
R1 is downstream of the proof, so this check cannot discharge any premise
of the root.

```bash
python3 -IB szpiro/r1.py inputs/wp-szpiro-s-conjecture.R1.lean >"$RUN/R1.lean"
LEAN_PATH="$RUN/proof:$ML_PATH:$RUN/abc" lean -j1 -DautoImplicit=false \
    -R "$RUN" -o "$RUN/R1.olean" "$RUN/R1.lean"
```

## Compatibility

At inspection [PR #199762](https://github.com/lefttosolve2/open-math-agents/pull/199762)
was open. Its Szpiro component by @joshuadc11 addresses the semistable
obligation, with a local coprimality step and a finite-exception abc hypothesis.
For the latter the exact Lean term `OAI.NumberTheory.ABC.abc` works by
definition of the radical. For the former, a common prime contradicts
`Szpiro.not_mult`. The two hypotheses were checked in isolation using the
declarations in reduction blob `84203a86e7b44c178bc0a15fc3eb852841dea920`
(lines 33–45). No check of that entire PR or its batch CI is implied.
The additive obligation requires the extra argument in this proof.

The [stock LTS environment](CORRESPONDENCE.md) uses Lean 4.33.1 and excludes
an OAI import. The direct proof is complete on the 4.34.1 stack. It would
need separate integration work before it could enter that checker. The
pinned 4.33.1 interface probes do not validate the full proof in that stack.
No claim of LTS acceptance or independent external review follows.
