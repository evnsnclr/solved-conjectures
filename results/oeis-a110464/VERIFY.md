# Verification of the standalone A110464 theorem

Run from the repository root. Use Python 3.11+ with assertions enabled,
the Lean 4.34.1 release at `5045d0056413266e57c625dcd7c365b10e377c52`,
and a prebuilt Mathlib checkout with the revisions in the
[manifest](../ramanujan-oeis-a000705/lean/lake-manifest.json). All output
directories below must be fresh. The actual runs used macOS arm64.

## Results on December 14, 2026

The [Lean log](evidence/lean.txt) shows 132,936 declarations reached
through types and values, plus 1,577 support declarations. An empty kernel
rechecked **134,513** in total, with zero extra declarations. The closure
contained only `propext`, `Classical.choice` and `Quot.sound` as axioms.
It reached 3,850 modules, including 597 OpenAI modules. The origin check
hashed 11,532 object files. All six rebuilt primary Alaoglu–Erdős .olean
digests matched the [earlier build](../ramanujan-oeis-a000705/evidence/receipt.json).

[Nanoda](evidence/nanoda.txt) checked 134,513 declarations with no errors.
The name and kind comparison matched every declaration. Its first
invocation failed in a final file-hash recheck because a string was passed
to a helper expecting a path. The original inputs and term digest were
reconciled before rerunning just the comparison with the corrected path.
The two term digests matched. Both kernel checks ran once.

[The receipt](evidence/receipt.json) binds sources, job IDs, outputs and
checker identities to one build. Its file digests use SHA-256.
The displayed Lean log omits the first machine-specific path line.
The Nanoda text combines the result and printed statements, trimming
the terminal blank line. The full logs and proof stream were retained locally.
The [nonauthor review](REVIEW.md) describes the checks on those records.

## Reproduction

Set `ML` to the absolute path of the pinned Mathlib checkout. Put Lean
on PATH. For the second kernel, set `EXPORTER` and `CHECKER` to the
absolute paths of the binaries described below. Use a fresh directory
inside this checkout. The full build compiles 800 OpenAI modules.

```sh
set -eu
R=results/oeis-a110464
D=$(mktemp -d "$PWD/.lake-a110464.XXXXXX")
export TMPDIR="$D"
curl -fsSL https://raw.githubusercontent.com/lefttosolve2/open-math-agents/f91bae8ae1e93fc2b4fac5a65a9aaa2bc54c29cd/statements/oeis-a110464.lean -o "$D/statement.lean"
python3 -IB "$R/check_target.py" "$D/statement.lean"
python3 -IB "$R/build.py" --mathlib "$ML" --out "$D/build"
python3 -IB "$R/replay.py" --build "$D/build" --out "$D/lean"
python3 -IB "$R/nanoda.py" --build "$D/build" --out "$D/nanoda" --exporter "$EXPORTER" --checker "$CHECKER"
python3 -IB "$R/compare_export.py" --kernel "$D/lean" --nanoda "$D/nanoda" --out "$D/compare"
```

The [pinned statement](evidence/target.json) is used only by the text
check. The recorded run added `--graph "$GRAPH"` to the build command
to reuse a validated [800-module build](../ramanujan-oeis-a000705/lean/rebuild.py).
For the optional source audit, prepare the [tree snapshots](#origin-snapshots)
in `$TREES` and run

```sh
python3 -IB "$R/origins.py" --build "$D/build" --kernel "$D/lean" --trees "$TREES" --out "$D/origins"
```

The independent checker step uses [lean4export](https://github.com/leanprover/lean4export/tree/076e8e57707e813375e8f9da8bf989799ace9680)
and [Nanoda](https://github.com/ammkrn/nanoda_lib/tree/7aa17cf6d5aca6a298db935f5a317076db2d1e25)
with zstd. The binaries were already built locally. The checker hash matches the prior [A000705 evidence](../ramanujan-oeis-a000705/evidence/receipt.json).
The exporter hash matches that project’s local regeneration log.
The [export build commands](../ramanujan-oeis-a000705/certificate/regenerate.py#L116-L134)
and [Cargo build](../ramanujan-oeis-a000705/certificate/build_checker.py)
document those tool versions. The binaries and compressed proof stay local.

## What each check establishes

1. **Statement.** [check_target.py](check_target.py) verifies the raw file's
   SHA-256 and Git blob, compares the exact definition body and root
   signature, then expands the predicate at both endpoints and the
   intermediate integer. The reviewer wrote
   [Reference.lean](lean/Reference.lean) before seeing solution files.
   A different specialist checked the expansion. [Compare.lean](lean/Compare.lean)
   proves equality of the actual type and reference by reflexivity, proves
   both implications by identity, and assigns the theorem directly.
2. **Build.** [build.py](build.py) reuses the adjacent
   [input validator](../ramanujan-oeis-a000705/lean/reproduce.py).
   It checks the 800 OpenAI sources against the selected manifest, the
   import graph, build records and 4,000 artifacts. It rebuilds six
   Alaoglu–Erdős modules and eight local modules in fresh output paths.
   Each compiler call has a start, launch, exit code and log. The five
   unused-binder warnings in the original reduction concern the copied
   universal statement. Its proof supplies both premises. The
   [eight axiom reports](evidence/axioms.txt) must each contain exactly
   the three listed foundation axioms.
3. **Lean replay.** [Replay.lean](lean/Replay.lean) imports the root at
   private transparency. It follows types and values transitively, adds
   inductive families, constructors, recursors and quotient support,
   checks required theorem names and origins, and checks axiom identities
   against Init. It rejects unknown origins, unsafe or partial dependencies,
   reference or challenge declarations, and unexpected axioms. Its command
   entry point is outside the mathematical closure. The driver replays
   into an empty kernel at trust level zero, then checks the recovered
   declarations against the originals. The [replay wrapper](replay.py)
   reconciles the resulting inventories and counts.
4. **Second kernel.** [nanoda.py](nanoda.py) exports only the root and its
   dependencies, records both pipeline exit codes at each step and runs
   Nanoda with an explicit axiom allowlist. Its pretty-printer omits
   proof bodies for display. [compare_export.py](compare_export.py) uses
   the [existing term reader](../ramanujan-oeis-a000705/certificate/terms.py)
   to compare every exported name and declaration kind with Lean's table.
   The fingerprints omit binder labels and hints. These comparisons alone
   do not check proofs.
5. **Origins.** [origins.py](origins.py) matches each kernel module path
   against its expected directory and hashes the resolved .olean files
   with available private and server companions. It checks the application
   and OpenAI objects against build records. It compares local Mathlib,
   Aesop and Batteries source files in the closure and all selected OpenAI
   source files with the corresponding GitHub tree entries. The 150
   Lean distribution modules come from the installed toolchain.

The local Mathlib directory has no Git metadata. A matching source blob
and an observed binary digest cannot establish the binary’s build history.
The checks rely on a stable local machine, the installed Lean distribution,
prebuilt dependencies and trusted checker executables. Nanoda consumes
the export produced by lean4export. The independent source reference and
Lean comparison address the possibility of proving a different statement.
No second machine or independent human review is claimed.

## Origin snapshots

To reconstruct the optional origin check outside this machine, save the
following public Git Trees API responses as `tree-NAME.json` under the
directory passed to `--trees`. For each entry use
`https://api.github.com/repos/OWNER/REPO/git/trees/REV` and append
`?recursive=1` for recursive rows. The large OpenAI response ends early.
Only its entry for `lean/OAI` is used. The three following rows walk that
subtree to a complete listing.

| Name | Repository | Revision or tree | Recursive |
| --- | --- | --- | --- |
| mathlib | leanprover-community/mathlib4 | `d13f23b723b8a846827a245b89c10fc7d3f11612` | yes |
| aesop | leanprover-community/aesop | `355695d523e41d0554926416cba2a2b3544fbbc9` | yes |
| batteries | leanprover-community/batteries | `f2effa3d803fda822b1f97b806c47cf2adfbcbc2` | yes |
| openai | openai/math | `0a7d702ba75db81ba09de7600adeefcd637588c1` | yes |
| oai | openai/math | `544a724ef26a588fb94664d82be9171941f72e35` | no |
| number | openai/math | `1f1b884d7553a170b9837512b13eea5394d9e210` | no |
| transcendence | openai/math | `e6d0db76af27c59536969917d48f8fbc2e1d3558` | yes |

## Submission boundary

[LTS at the frozen revision](https://github.com/lefttosolve2/open-math-agents/blob/f91bae8ae1e93fc2b4fac5a65a9aaa2bc54c29cd/tools/lint.py#L885-L895)
requires the assigned import first and permits only Mathlib imports after
it. The challenge expects `OMA.solution` typed from the statement. The
catalogue’s [Formal Conjectures pin](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/lean-toolchain)
uses Lean 4.33.1. This proof directly defines `OMA.S_oeis_a110464.main`
with separate local imports. It cannot be submitted unchanged.
No LTS check, lease, submission or external communication was attempted.
