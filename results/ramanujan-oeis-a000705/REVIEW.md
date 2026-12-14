# Verification of OEIS A000705

[Proof](PROOF.md) · [Lean root](lean/RamanujanOEIS.lean) · [Sources](lean/CREDITS.md) · [Release files](https://github.com/evnsnclr/solved-conjectures/releases/tag/v1.4.0)

## Results

| Check | Scope | Result |
| --- | --- | --- |
| [Single-root Lean replay](evidence/root.txt) | 132,880 direct declarations and 1,577 for support | 134,457 accepted |
| [Full Lean replay](evidence/kernel.txt) | 19 targets including the indexed OEIS theorem | 134,662 accepted |
| [Nanoda proof](evidence/proof-checker.txt) | [Exported statements](evidence/proof-printed.txt) and proof terms | 134,662 accepted |
| [Nanoda reference](evidence/reference-checker.txt) | [Separate specifications](evidence/reference-printed.txt) and controls | 18,743 accepted |
| [Expression comparison](evidence/comparison.json) | 21 theorem types, 11 definitions, nine changed specifications | All controls distinguished, zero differences across 18,711 common declarations |

The [receipt](evidence/receipt.json) records compiler versions, object
hashes, comparison inputs and replay results. Machine paths have been
omitted from the published evidence. The only [axioms](evidence/axioms.json)
are `propext`, `Classical.choice` and `Quot.sound`. Nanoda supports the
standard natural-number and string extensions. Quotient primitives are
handled separately.

The [Lean driver](lean/checks/ReplaySuite.lean) follows types and proof
bodies, adds inductive and quotient support, then replays into an empty
trust-zero kernel and compares every declaration. The root is exactly
R1 applied to H1 and H2. The full source rebuild compiled all 800
selected OpenAI modules using Lean 4.34.1 and prebuilt Mathlib at
`d13f23b723b8a846827a245b89c10fc7d3f11612`. It reproduced the same
application objects and the same proof export. The separate Lean4Lean
port also checked the full set with one additional conjunction. It shares
implementation ancestry with the native kernel.

## Check the files

From the repository root, run the following with Python 3.11 or newer.
To check the downloaded files too, put all six release assets in one
directory and add the optional argument shown on the second line.

```sh
python3 -IB results/ramanujan-oeis-a000705/check_release.py
python3 -IB results/ramanujan-oeis-a000705/check_release.py --assets /path/to/downloads
```

These commands check source and evidence integrity. To verify proof
terms, use the offline replay.

## Offline check

Download the [certificate archive](https://github.com/evnsnclr/solved-conjectures/releases/download/v1.4.0/ramanujan-oeis-a000705-certificate.tar).
With Python 3.11+, zstd, Rust, Cargo and a working linker, run this from
the repository root. Choose a new output path for each run.

```sh
python3 -IB results/ramanujan-oeis-a000705/certificate/replay.py \
  --archive /path/to/ramanujan-oeis-a000705-certificate.tar \
  --out /path/to/new-check
```

The [launcher](certificate/replay.py) pins the corrected archive hash and
both streams. It builds [Nanoda](https://github.com/ammkrn/nanoda_lib/tree/7aa17cf6d5aca6a298db935f5a317076db2d1e25)
offline with 28 bundled Cargo dependencies and checks both exports.
The final file `pass.json` records the result. The original run used Rust
1.94.0. No Lean installation or network access is needed after download.

For the [Lean build](lean/README.md), use the checkout or the [source archive](https://github.com/evnsnclr/solved-conjectures/releases/download/v1.4.0/ramanujan-oeis-a000705-lean.tar.gz).
The [elementary archive](https://github.com/evnsnclr/solved-conjectures/releases/download/v1.4.0/ramanujan-oeis-a000705-elementary.tar.gz)
proves that even adjacent divisibility implies H2 under the weak convention.
Its 18,621-declaration replay is independent of the deep proof. It also
supplies the prerequisites for the [arithmetic diagnostic](arithmetic/README.md).
The archives retain their original build-time wording and filenames so
their digests agree with the checked artifacts.

## Correspondence, review and limits

The [question](arithmetic/question.lean.txt) is kept as text. The proof
imports the [definition](lean/OEIS/Definition.lean) without the question's
placeholder. [Direct Lean comparisons](certificate/CheckEvery.lean) and
the [export comparison](certificate/verify.py) check the statements.
One first comparison failed because Lean extracted numeral evidence
in an auxiliary reference for the initial interval. [Aligned](certificate/Aligned.lean)
elaborates that proposition as a type and checks its original form by
reflexivity. The root and proof terms were unchanged.

A separate Codex reviewer knew the proposed argument and worked on the
same machine. The reviewer built Nanoda afresh, replayed both streams,
read the expression trees independently and repeated the exact root
replay in an empty Lean kernel. All 134,457 root inventory rows matched
in order. The reviewer tested [two single-row changes](evidence/mutations.json)
to the root. The checker rejected the [unsupported axiom](evidence/axiom-rejection.txt)
and the [proposition substituted for its proof](evidence/body-rejection.txt).
The corrected archive changed the optional macOS stack-limit launcher,
its guide and checksums after a failure before replay. Both checked
streams remained identical. The corrected launcher subsequently passed.

The two-prime theorem uses the ordinary complex four exponentials result
from OpenAI. The local Left to Solve 4.33.1 import policy blocked the extra
module before elaboration. The complete 4.34.1 proof has no such premise
left open. The checks rely on the implementations, toolchains and formal
interpretation. They establish no outside peer review or platform acceptance.
