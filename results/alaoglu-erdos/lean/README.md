# Alaoglu–Erdős · two rational powers of distinct primes

The theorem in [AlaogluErdos.lean](AlaogluErdos.lean)
has the original name and full binder list from [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/Wikipedia/ColossallyAbundantNumber.lean#L177-L185).
For any distinct primes $p,q$ and any real $x$, rationality of $p^x$ and $q^x$ forces $x$ to be an integer.

See the [mathematical argument](https://github.com/evnsnclr/solved-conjectures/blob/v1.2.0/results/alaoglu-erdos/PROOF.md)
and [verification record](https://github.com/evnsnclr/solved-conjectures/blob/v1.2.0/results/alaoglu-erdos/REVIEW.md).

## Reproduction

Work in this directory or in a fresh extraction of `alaoglu-erdos-lean.tar.gz`.
For the archive, check `shasum -a 256 -c SHA256SUMS` inside `alaoglu-erdos-lean`
first. Linux users can use `sha256sum -c SHA256SUMS`.

Use Lean 4.34.1 with Mathlib d13f23b723b8a846827a245b89c10fc7d3f11612
and its dependencies at the revisions in [lake-manifest.json](lake-manifest.json).
The tested build uses the Lean compiler directly with prebuilt Mathlib
dependencies. Set `PATH` for the pinned compiler and `LEAN_PATH` for those
libraries. For a fresh checkout with elan and network access, the following
Lake setup should provide the environment. The fresh Lake setup has not
been tested on a second machine.

```sh
lake exe cache get
lake env bash
```

In that shell, or a shell with the same pinned dependencies already configured,
run the following with Python 3.11+ on a Unix-like system. Use new output
directories each time. The first command checks the selected source digests
and compiles the 800 upstream modules. The loop adds the application, both
proofs and the correspondence checks. The last command replays the primary
proof in the Lean kernel.

```sh
set -eu
python3 -IB rebuild.py --out objects --workers 2
export LEAN_PATH="$PWD/objects:$LEAN_PATH"
mkdir -p objects/AE
for name in Reference AE/Reduction AE/Original AE/Current AE/JointFour AE/FourExponentials AE/H1 AlaogluErdos CurrentProof CheckRoot
do
  lean -j1 -DautoImplicit=false -o "objects/$name.olean" "$name.lean"
done
mkdir replay
lean -j2 --run Replay.lean AlaogluErdos ColossallyAbundantNumber.alaoglu_erdos_prime_powers_rational_conjecture final replay
```

CheckRoot compares both theorems with a Mathlib-only statement by reflexivity,
checks the ordinary complex four exponentials type, makes the H1 assignment
and prints axiom reports. Replay checks the primary proof from an empty Lean
kernel at trust level zero. Its output inventories include paths on the
machine running it. No Formal Conjectures or challenge placeholders are used.
The separate proof export can be checked offline in Nanoda.

## Sources and changes

* The 800 files under OAI come unchanged from [OpenAI](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean).
  See [selected.json](selected.json) for the Git blob IDs, import lists and SHA-256 digests.
  [AE/JointFour](AE/JointFour.lean) extracts lines 372–375 of Proofs/JointPeriods.lean
  with just the needed imports. [AE/FourExponentials](AE/FourExponentials.lean)
  changes that import and adds an attribution comment. The theorem uses the
  first projection of the conjunction. No restriction to bases 2 and 3 enters the proof.
* [@LordMike's R1](https://github.com/lefttosolve2/open-math-agents/pull/13036)
  imports Mathlib here and spells out the target type. Source comments
  describe the status when written. [AE/H1](AE/H1.lean) is the direct assignment.
  [@ppleskov's original H2](https://github.com/lefttosolve2/open-math-agents/pull/24685)
  supplies the primary proof via factorization and reciprocals.
  [CurrentProof](CurrentProof.lean) uses the valuation proof by
  [@fluxxnexus](https://github.com/lefttosolve2/open-math-agents/pull/32555)
  with the import edit by [@hafidh561](https://github.com/lefttosolve2/open-math-agents/pull/41446).
  The H2 adaptations change only the import and final name plus credit comments.
  The reduction and current H2 are from [this LTS revision](https://github.com/lefttosolve2/open-math-agents/tree/668073a07a1a2c3555239fc30f6dade0e3ad2336).
* The root and its reference adapt the target by the Formal Conjectures Authors,
  copyright 2026. Their Exponentials statement dates from 2025. The replay driver adapts Evan Sinclair Smith's
  [Erdős 364 checker](https://github.com/evnsnclr/solved-conjectures/tree/33d4a5131ef52f60a8e6c847c98292bc5daff7c4)
  to this dependency graph. Local work integrates and checks the sources.
  The LICENSE files apply to the respective upstream projects. See [NOTICE-LTS](NOTICE-LTS).

This build uses a different toolchain from the pinned LTS project (Lean 4.33.1).
The LTS step checker rejected the extra OpenAI import. We make no claim of
LTS acceptance or priority.
