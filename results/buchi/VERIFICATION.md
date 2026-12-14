# Reproducing the Büchi result

The proof root is [`Buchi.buchi_problem`](lean/BuchiRoot.lean#L20-L23).
The solution does not import any other solved conjecture or the challenge.
The evidence here concerns that theorem. Earlier certificates in this
repository cover different results.

## Rebuild and replay

Work at the root of this checkout with Python 3.11 or newer, Lean 4.34.1
on `PATH`, and a `LEAN_PATH` containing only compiled Mathlib at
`d13f23b723b8a846827a245b89c10fc7d3f11612` and its packages. Set `OAI`
to an absolute build directory with `OAI/` and `records/` produced by
[the repository runner](../../lean/run.py). The recorded run reused
these prerequisites read-only. If a new build is necessary, the
[Mathlib setup](../../docs/verification.md#lean-source-build) gives the
pinned Lake project. After setting the environment, the following creates
the upstream objects and the original reference project's 38 modules.
The latter are unused in this proof.

```sh
python3 -IB lean/run.py --verify-only
OAI="$PWD/build/oai"
python3 -IB lean/run.py --jobs 2 --build "$OAI"
```

With `OAI` available, use fresh destinations for each run. The local
`verify-02` and `transfer-01` runs used the same commands with those
directory names. Verify the exit status and the final verdict of each.

```sh
python3 -IB results/buchi/verify.py --oai "$OAI" --out build/buchi
sh results/buchi/supplement/replay.sh build/buchi build/transfer
```

The [main runner](verify.py) checks source pins and cache records, compiles
the reference with Mathlib only, and compiles the application in an empty
output directory with auto-implicit variables disabled and warnings as
errors. It runs the [isolated comparison](lean/CompareBuchi.lean) and
the unmodified [dependency and replay checker](../../scripts/DependencyReplay.lean)
in `with-forms` mode. Its `final` mode is specific to Erdős 364.
The [supplement runner](supplement/replay.sh) uses the same
`BuchiFinish.olean` and Mathlib without OAI.

To check the actual proof export, set `EXPORTER` and `NANODA` to absolute
executable paths and install `zstd` on `PATH`. The cached tools were
identified by the earlier project as
[lean4export](https://github.com/leanprover/lean4export/tree/076e8e57707e813375e8f9da8bf989799ace9680)
and [Nanoda](https://github.com/ammkrn/nanoda_lib/tree/7aa17cf6d5aca6a298db935f5a317076db2d1e25).
Use the exporter built against the same Lean release. The scripts do not
download tools or modify the application run.

```sh
python3 -IB results/buchi/external.py --run build/buchi \
  --exporter "$EXPORTER" --nanoda "$NANODA" --out build/nanoda
python3 -IB results/buchi/compare_export.py --run build/buchi \
  --proof build/nanoda --exporter "$EXPORTER" --out build/export-comparison
```

For another kernel implementation, use the [small driver](checks/Recheck.lean)
from Evan Sinclair Smith's local verification project, built against
[Lean4Lean](https://github.com/digama0/lean4lean/tree/0048ed71e784ecb5344de3c056cc415e8564f016).
Here `RECHECK` is the native executable. The driver imports the compiled
module, uses the requested theorem to seed an empty replay, and checks
the target's stored type, value, universe parameters and required dependencies.

```sh
(
  ulimit -s "$(ulimit -Hs)"
  export LEAN_SYSROOT="$(lean --print-prefix)"
  export LEAN_PATH="$PWD/build/buchi/objects:$OAI:$LEAN_PATH"
  "$RECHECK" BuchiRoot Buchi.buchi_problem \
    OAI.NumberTheory.Vojta.Unbounded.LinearForms.uniformFormsBound \
    Buchi.finite_long_blocks Buchi.Forms.equation \
    Buchi.finite_badPairs_of_polynomial_escape Buchi.isBuchi_card_add
)
```

## What the recorded runs establish

**Statement.** The separate specialist transcribed [the reference](lean/BuchiReference.lean)
from the frozen source before seeing local proof code. They had seen the
brief, proposed strategy and public notes. Its SHA-256 is
`b16b50e7f210460f5ec6b373f3d4e379c2dc6bf5bad3f5feca3d464524aad00a`.
The comparator was also sealed. [The successful comparison](checks/comparison.txt)
loaded the two modules in separate environments, compared predicate type
and value, and compared the theorem type to the reference proposition
after renaming just the reference predicate. The 2,034 shared dependencies
of the statement agreed in declaration data and origin. Including index
$M$ or specifying length 27 gave different terms. These controls test
literal correspondence, irrespective of logical equivalence.

The first attempt `verify-01` failed this strict check. The candidate used
`NPow.ofPow Int.instNatPow` where the reference used
`Monoid.toNPow Int.instMonoid`. A joint diagnostic proved definitional
equality by reflexivity. The sole candidate change was adding the import
`Mathlib.Algebra.Ring.Int.Defs` to BuchiFinish to align elaboration. The
reference and comparator remained sealed. The first run stopped before
replay. [The successful run](checks/lean.json) rebuilt all local objects.

**Proof closure.** [The kernel transcript](checks/kernel.txt) records
103,221 declarations reached from types and values, including proof and
opaque bodies, and 1,186 further supporting declarations. The total of
104,407 spans 3,286 modules. Of these, 13,837 declarations in 558 modules
come from OAI. There are eight local proof modules. The direct path
`Buchi.buchi_problem → Buchi.finite_long_blocks → OAI.NumberTheory.Vojta.Unbounded.LinearForms.uniformFormsBound`
ends at a theorem in `LinearForms.Bounds`. The closure contains no reference,
comparator, reported unsafe or partial dependency, unidentified origin,
or extra axiom. Replay from an empty Lean kernel environment at trust
level zero accepted every declaration with zero generated extras.
[The printed axiom inventory](checks/axioms.txt) and the full traversal
agree on `propext`, `Classical.choice` and `Quot.sound`. The checker
compares these foundations with the declarations in Init. The proof
sources use no admitted statements or `native_decide`. Checker executables
use Lean's environment APIs outside the mathematical dependency graph.

**Independent Rust kernel.** The [export and check receipt](checks/nanoda.json)
binds the object hashes to a 160,969,398-byte compressed export. Nanoda
[checked 104,407 declarations](checks/nanoda.txt) with the
[three-axiom configuration](checks/nanoda-config.json).
[Human-readable output](checks/printed.txt) elides proofs only in the
printer. The checker receives the bodies. The export started after the
strict comparison and overlapped the Lean replay. Object hashes in both
receipts agree. The later [export comparison](checks/export-comparison.json)
also matches that exact stream to a fresh export of the sealed reference.
[The comparison script](compare_export.py) uses the project's
[term fingerprints](../../scripts/terms.py), renaming only the reference
predicate in the reference stream. It checks the predicate type and body,
the theorem type, both controls and all 2,034 common declarations. The
fingerprints omit bound names, binder hints and the let dependency flag.

**Lean4Lean.** The [native driver receipt](checks/lean4lean.txt) records
exit zero with the identical target type and proof body, the five required
dependencies and the same three axioms. Its 101,006 additions plus 1,778
constructors and 1,623 recursors account for 104,407 declarations. The
[port](https://github.com/digama0/lean4lean/blob/0048ed71e784ecb5344de3c056cc415e8564f016/Lean4Lean/Replay.lean#L199-L250)
processes constructors and recursors with their inductive types. It uses
the same Lean objects as the original kernel. The driver and input hashes
matched before and after the run.

**Separate conditional transfer.** [The supplement receipt](checks/transfer.txt)
covers all 18,349 declarations for `Buchi.Pasten.from_pasten`. The replay
includes the transfers for rational and integer polynomials and
`Buchi.of_finite_B27`. That last theorem is outside the unconditional
root's closure. The supplement assumes `rationalQuadratics.Finite` in its
statement and imports no OpenAI theorem. No such premise occurs in the
root. [The 27-point argument](PASTEN.md) documents what remains informal.

## Provenance and review limits

The [pinned-tree comparison](checks/upstream.txt) matched the Git blobs
of 643 NumberTheory files and the raw bytes of three additional upstream
files. The main run also checked the 646 local files against the pinned
manifest, compared source and object hashes to their successful build
records and fingerprinted all corresponding object parts before and
after replay. The read-only Mathlib cache lacked Git metadata. The three
direct reference source files matched their pinned upstream bytes. The
entire dependency cache and the checker binaries were not rebuilt from
source in this investigation. The checks rely on the stated foundations,
the checkers, primitives, exporter, input identity and local machine.
No integrity check alone establishes the theorem.

The exact-rational [preliminary test](checks/check_triples.py) covered the
29 coordinate functionals on all $\binom{27}{3}$ triples. Its
[84,825 checks](checks/triples.txt) guided the choice of interpolation.
The Lean proof establishes the local estimate uniformly at every place.

The nonauthor adversarial reviewer first inspected only the problem,
public sources and setup material. In a second phase the reviewer saw
the candidate, reference, source audit and producer diagnostics. They
challenged the direction of the shears, simultaneous divisibility, the
archimedean loss, the radical of the extra coordinate, vanishing entries,
the enlarged degree, identically vanishing specializations, signs and
endpoints. They found no material gap, checked the exact source and
counted the root and supplement inventories independently. They reviewed
the stronger paper argument separately. The lead clarified $r\ge1$ and
which primes are inverted in the counting model after this review.
The reviewer also independently parsed the names in both exports and
confirmed the counts. The Lean4Lean receipt reconciles totals without
providing a second inventory for name-by-name comparison.
The reviewer did not run a second build or kernel. This is internal
nonauthor review, with no claim of external peer review.

[Input hashes](checks/inputs.sha256) identify the public source snapshots.
The machine receipts are exact copies. The comparison and kernel excerpts
omit their first line containing absolute paths. The printer excerpt omits
one final blank line. Append one newline to recover the exact bytes covered
by the Nanoda receipt. The reproduction commands generate the full logs,
dependency inventories and export streams locally. No prebuilt certificate
is included in this directory.
