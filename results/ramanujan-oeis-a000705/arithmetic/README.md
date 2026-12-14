# Check the arithmetic meaning and the rational case

This optional check uses the elementary archive from the [release](https://github.com/evnsnclr/solved-conjectures/releases/tag/v1.4.0). It rebuilds **only** the definition, domain and R1,
then checks the additional arithmetic specification. It requires the
same local Lean 4.34.1 and prebuilt Mathlib as the [Lean build](../lean/README.md).

~~~sh
python3 -IB reproduce.py --archive /path/to/ramanujan-oeis-a000705-elementary.tar.gz --mathlib /absolute/path/to/mathlib4 --out /absolute/path/to/new-check
~~~

[Extensional.lean](Extensional.lean) counts positive divisors by testing
remainders from 1 to the integer. It compares cross products using the
real logarithm and exponential. A prime multiplier has size at least
two and no divisors except one and itself. The two main equivalences
use their own candidate and competitor cutoffs. Neither requires the
other equivalence. Each allows every tie and separate witnesses at
the endpoints.

The rational check specializes @Gallium71’s R1 argument to **every**
positive rational via its numerator and denominator. It includes the
genuine tie at exponent 1 for base 2. [ReplayArithmetic.lean](ReplayArithmetic.lean)
replays the combined result from an empty kernel. The checked closure
has 17,599 declarations, with no H1 or H2 proof, completed root or
imported OpenAI proof. This package alone does not rule out an irrational
collision. See the main proof for that step.

The [original question](question.lean.txt) is a text input for statement
comparison. Its placeholder is never compiled. The other reference is
read as text from the elementary archive. The tool checks the original
definition, both endpoint statements and the literal OEIS definition
by their source bodies. Read the retained formal declarations for the
exact quantifiers. A successful run records `pass.json`, `replay.log`,
the Lean objects and an inventory in the new directory.

The [pinned question](https://github.com/lefttosolve2/open-math-agents/blob/efd9f219734fd1719e0741ccba32058836d4cb1f/statements/oeis-a000705.lean)
is by @Dugongue, with the original header preserved. [R1](https://github.com/lefttosolve2/open-math-agents/pull/33999)
is by @Gallium71. The independent convention checks are part of Evan
Sinclair Smith’s investigation with Codex. The replay driver adapts
his earlier dependency checker. See the accompanying license, notice
and the elementary archive for the full attribution.
