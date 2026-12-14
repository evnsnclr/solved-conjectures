# Statement, conductor and Left to Solve checks

## Scope and provenance

The [statement](https://github.com/lefttosolve2/open-math-agents/blob/2c7498d1b0883f7ed84e574669756e58e53cd50f/statements/wp-szpiro-s-conjecture.lean#L19-L34)
and [reduction R1](https://github.com/lefttosolve2/open-math-agents/blob/2c7498d1b0883f7ed84e574669756e58e53cd50f/reductions/wp-szpiro-s-conjecture.R1.lean)
credit **@LordMike**. Copyright 2026 Guillaume Baud and the Left to Solve contributors.
The [upstream notice](https://github.com/lefttosolve2/open-math-agents/blob/62fc64605898eacb8264dc57eba0692d4f820949/NOTICE)
covers the Lean sources under [Apache 2.0](../alaoglu-erdos/lean/LICENSE-LTS).
The local statement and R1 match the Git blob IDs at the [observed main revision](https://github.com/lefttosolve2/open-math-agents/tree/62fc64605898eacb8264dc57eba0692d4f820949)
on 14 December 2026, respectively `8e0043912d0b0dd5171c26d795e312d37fe6b113` and
`4482b7a60a45fe5b753767c613f8d5823692dc8a`. The upstream SHA-256 hashes
are in [evidence.json](evidence.json).

[Reference.lean](lean/Reference.lean) was extracted from the pinned statement independently
of the new proof. Under a fresh namespace it keeps the definition of `N` and turns the
type of `main` into a proposition. It imports only Mathlib. The quantifier order
requires a single positive real constant for each positive real ε, independent of the
model. All five integral coefficients are unrestricted except for nonsingularity and
minimality at **every** prime. The bound compares the real cast of the absolute
integer discriminant with a real power of the real cast of a natural number.

[Compare.lean](lean/Compare.lean) imports both the detached reference and the standalone
root. It assigns the theorem to the reference proposition, checks the type and
conductor by reflexivity and also calls the [Lean kernel's equality test](https://github.com/leanprover/lean4/blob/5045d0056413266e57c625dcd7c365b10e377c52/src/Lean/Environment.lean#L2788-L2799)
on the expressions. It compares the two conductor types and bodies before renaming
the reference conductor in the expected type. Separate negative controls use
$7+\varepsilon$ and an additive factor $p^3$. A kernel exception fails
either kind of check. This is definitional equality, including proof irrelevance.
An initial raw expression comparison failed even for two identical transcriptions
because Lean generated different names for auxiliary proofs. The offline comparison
commands add no dependency to the theorem. Check the actual theorem's dependency
closure and axiom list separately.

## Local meaning of the product

At the LTS Mathlib revision, [Reduction.lean](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/AlgebraicGeometry/EllipticCurve/Reduction.lean#L212-L242)
defines `IsMinimal` by comparing the identity with all changes over the fraction
field whose resulting equation has integral coefficients. The multiplicative
valuation of the discriminant is maximal. In the linear order this minimizes the
ordinary order of vanishing. The alternative value assigned to nonintegral models
cannot affect the comparison. In particular, a rescaling argument must exhibit
**integral output**. [VariableChange.lean](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/AlgebraicGeometry/EllipticCurve/VariableChange.lean#L210-L223)
scales $c_4,c_6,\Delta$ by $u^{-4},u^{-6},u^{-12}$.

For a prime divisor of the discriminant, the [multiplicative reduction predicate](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/AlgebraicGeometry/EllipticCurve/Reduction.lean#L278-L313)
requires minimality, discriminant valuation below one, and **$c_4$** valuation one.
Its comment says $a_4$ in error. [ConductorCheck.lean](lean/ConductorCheck.lean) proves
that on the minimal models in question this gives exactly

$$
 N(W)=\prod_{p\mid |\Delta|}\begin{cases}
 p^2 & p\mid c_4,\\
 p & p\nmid c_4 .
 \end{cases}
$$

The proof uses the [maximal ideal criterion](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/RingTheory/DedekindDomain/AdicValuation.lean#L355-L365)
and [integer divisibility in the p-adics](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/NumberTheory/Padics/PadicIntegers.lean#L283-L285).
There is no restriction to primes at least five or to split multiplicative reduction.
The nonprime branch of the product is unreachable. The empty product is one for
$|\Delta|=1$. The same convention in Lean at $\Delta=0$ has no bearing on the root,
which excludes singular models. Without minimality the negative branch of the
predicate need not signify additive reduction.

The bridge to the usual conductor $f$ uses ordinary mathematics outside this
Lean statement. Silverman, [*The Arithmetic of Elliptic Curves*, 2nd ed., VII.5.1 and VIII.8.2–3](https://www.pdmi.ras.ru/~lowdimma/BSD/Silverman-Arithmetic_of_EC.pdf)
gives the reduction criterion and existence of a global minimal model over the rationals.
The [local conductor exponents](https://www.lmfdb.org/knowledge/show/ec.conductor)
give $N\mid f\mid 2^6 3^3 N$, with the excess supported at additive primes 2 and 3.
Thus the LTS bound implies the usual one with the same constant. The reverse
direction multiplies the constant by at most $1728^{6+\varepsilon}$.
See the [source review](SOURCES.md) for the underlying bounds and errata.

## The R1 obligations

[H1 and H2](https://github.com/lefttosolve2/open-math-agents/blob/62fc64605898eacb8264dc57eba0692d4f820949/reductions/wp-szpiro-s-conjecture.R1.lean#L163-L223)
together are equivalent to the root. R1 supplies the reverse direction of
`target ↔ H1 ∧ H2`. It uses a local prime-by-prime estimate with constant one
when multiplicative valuations are at most six and other bad valuations at most
twelve. On failure, some valuation is at least seven, the discriminant size is
at least 128, and $N\ge2$. H1 applies when all bad primes are multiplicative.
H2 requires some additive prime, which can be distinct from the prime violating
the valuation bounds. The maximum of one and the two constants works uniformly.

For the forward direction H1 follows by specializing the root and using R1's
semistable identity for $N$. H2 is a specialization. The check below proves the
equivalence in Lean. It provides neither unconditional obligation in isolation.

## Standalone verification and LTS compatibility

The [LTS catalogue](https://github.com/lefttosolve2/open-math-agents/blob/62fc64605898eacb8264dc57eba0692d4f820949/data/catalog.json)
pins Formal Conjectures at `9097e2f90e66d2f6244209cb1c07f7120d17ec53`,
with [Lean 4.33.1](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/lean-toolchain)
and [Mathlib 0df444a3](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/lake-manifest.json#L1-L13).
The OpenAI proof uses Lean 4.34.1 and Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`.
The two revisions of `AlgebraicGeometry/EllipticCurve/Reduction.lean` agree on
integrality, minimality and reduction. The later file adds lemmas on descending
changes of variables and removes one elaboration option.

* The [workflow](https://github.com/lefttosolve2/open-math-agents/blob/62fc64605898eacb8264dc57eba0692d4f820949/.github/workflows/check-proof.yml#L35-L56)
checks one changed proof file. The [linter](https://github.com/lefttosolve2/open-math-agents/blob/62fc64605898eacb8264dc57eba0692d4f820949/tools/lint.py#L856-L907)
requires the first import `OMAStatements.S_wp_szpiro_s_conjecture`, followed only
by optional Mathlib imports. The [size exceptions](https://github.com/lefttosolve2/open-math-agents/blob/62fc64605898eacb8264dc57eba0692d4f820949/tools/large_proofs.txt)
omit this problem, leaving the 512 KiB cap.
* A positive [root submission](https://github.com/lefttosolve2/open-math-agents/blob/62fc64605898eacb8264dc57eba0692d4f820949/tools/lint.py#L949-L956)
would require `theorem OMA.solution : type_of% @OMA.S_wp_szpiro_s_conjecture.main := ...`.
The [guard](https://github.com/lefttosolve2/open-math-agents/blob/62fc64605898eacb8264dc57eba0692d4f820949/tools/oma_guard.lean)
checks against the imported type using absolute names. The [axiom audit](https://github.com/lefttosolve2/open-math-agents/blob/62fc64605898eacb8264dc57eba0692d4f820949/tools/check.sh#L397-L429)
allows only `propext`, `Classical.choice` and `Quot.sound`. A theorem type may
be inspected without using the theorem as a proof.
* The local LTS probe reported `unknown module prefix 'OAI'` (exit 1).
Even an added search path would leave the import restriction in place. The
standalone source tree therefore cannot be used unchanged as a submission.
A permitted dependency or a self-contained proof satisfying the checker would
require a separate integration test. The probe used read-only cached objects.
It was neither a clean LTS build nor an evaluation by the official workflow.

### Reproduction of the isolated interface checks

Start in the prepared run directory after the [setup and LTS downloads](VERIFY.md#reproduction-from-source). Use Bash with fresh output. Set `FC` to a read-only
checkout of the pinned Formal Conjectures with its pinned packages prebuilt, and
`LEAN` to the absolute 4.33.1 executable. Use the two pinned files in
`inputs/`. The following code checks the detached extraction against the
pinned input, removes the statement import from R1 and supplies the exact
proposition directly. Its last step adds the converse in the same file so it
can reuse the private semistable lemma.

```bash
set -eu
umask 077
mkdir -p scratch/formal
OUT="$(mktemp -d "$PWD/scratch/formal/verify-szpiro.XXXXXX")"
export OUT
export TMPDIR="$OUT" LEAN_NUM_THREADS=1
test "$(git -C "$FC" rev-parse HEAD)" = 9097e2f90e66d2f6244209cb1c07f7120d17ec53
test "$(git -C "$FC/.lake/packages/mathlib" rev-parse HEAD)" = 0df444a360eaa60ab8c11dca51a86af692955474
"$LEAN" --version
export LEAN_PATH="$FC/.lake/build/lib/lean"
for p in "$FC"/.lake/packages/*; do
  if test -d "$p/.lake/build/lib/lean"; then
    LEAN_PATH="$LEAN_PATH:$p/.lake/build/lib/lean"
  fi
done
python3 -IB - <<'PY'
import hashlib, os
from pathlib import Path
out = Path(os.environ["OUT"])
def load(name, sha):
    data = (Path("inputs") / name).read_bytes()
    assert hashlib.sha256(data).hexdigest() == sha
    return data.decode()
s = load("wp-szpiro-s-conjecture.lean", "31f2f791d8bf74a013543388b467a55bc44c9eeaa2fca4b90187b6eac9dd65d8")
r = load("wp-szpiro-s-conjecture.R1.lean", "929f37b444882d513523d2204a73f47c659b4f65dece6ee3c179bf229c533930")
ns = "OMA.S_wp_szpiro_s_conjecture"
ref = Path("szpiro/Reference.lean").read_text()
body = s[s.index("namespace " + ns):s.index(" := by\n  sorry")]
body = body.replace("theorem main : ", "def target : Prop :=\n  ") + "\n\nend " + ns + "\n"
assert ref[ref.index("namespace SzpiroReference"):] == body.replace(ns, "SzpiroReference")
n = Path("szpiro/Conductor.lean").read_text()
t = Path("szpiro/Root.lean").read_text()
def conductor(text):
    return text[text.index("open Classical in"):].split("\n\n", 1)[0]
def statement(text):
    return text[text.index("theorem main : "):].split(" := by", 1)[0]
assert conductor(s) == conductor(n) and statement(s) == statement(t)
header = ref[:ref.index("namespace SzpiroReference")].replace("changes the namespace and ", "")
clean = r.replace("import OMAStatements.S_wp_szpiro_s_conjecture", header + body)
clean = clean.replace("type_of% @" + ns + ".main", ns + ".target")
clean += "\n#print axioms OMA.R_wp_szpiro_s_conjecture_R1.main\n"
assert hashlib.sha256(clean.encode()).hexdigest() == "7f0971001c7519f1e13b65636896850c78dfaaa779068bb42bb57c18786ed156"
(out / "R1.lean").write_text(clean)
(out / "Probe.lean").write_text("import OAI.NumberTheory.ABC.Main\n")
PY
cp "$OUT/R1.lean" "$OUT/R1Equiv.lean"
cat >> "$OUT/R1Equiv.lean" <<'LEAN'

namespace OMA.R_wp_szpiro_s_conjecture_R1

theorem target_iff : OMA.S_wp_szpiro_s_conjecture.target ↔ H1 ∧ H2 := by
  constructor
  · intro h
    constructor
    · intro ε hε
      obtain ⟨C, hC, hW⟩ := h ε hε
      refine ⟨C, hC, fun W hn _ _ hm hs => ?_⟩
      rw [← semistable_conductor_eq_radical W hs]
      exact hW W hn hm
    · intro ε hε
      obtain ⟨C, hC, hW⟩ := h ε hε
      exact ⟨C, hC, fun W hn _ _ hm _ _ => hW W hn hm⟩
  · exact fun h => main h.1 h.2

end OMA.R_wp_szpiro_s_conjecture_R1

#print axioms OMA.R_wp_szpiro_s_conjecture_R1.target_iff
LEAN
op=(-j1 -DautoImplicit=false -DrelaxedAutoImplicit=false)
if "$LEAN" "${op[@]}" -R "$OUT" "$OUT/Probe.lean" > "$OUT/probe.log" 2>&1; then
  echo 'Import available. Reassess the environment.'
  exit 1
fi
grep -F "unknown module prefix 'OAI'" "$OUT/probe.log"
for name in R1 R1Equiv; do
  "$LEAN" "${op[@]}" -R "$OUT" -o "$OUT/$name.olean" "$OUT/$name.lean"
done
"$LEAN" "${op[@]}" -R szpiro -o "$OUT/Reference.olean" szpiro/Reference.lean
LEAN_PATH="$OUT:$LEAN_PATH" "$LEAN" "${op[@]}" -R szpiro szpiro/ConductorCheck.lean
```

The conductor definition and root theorem type in the standalone sources
matched the pinned text byte for byte. The isolated R1 check (06:30 UTC) and the equivalence (06:32 UTC) each
exited 0 and reported only the three allowed axioms. SHA-256 for the latter's
source is `9039003c553e5bfda1d21703aca2c35c7c85e5d5e2acdd84aefadcbd78a5ca88`.
The detached reference and the identical `ConductorCheck.lean` source (tested as
`NInvariant5.lean`, SHA-256 `b2a840edc2d424aa600502f4d6036ec680c3cff4915b546e1ab8e4909eb4ef41`)
passed on both toolchains. The arithmetic identity
reported only the same three axioms. These tests cover the reduction and the
interface. The standalone root requires its own proof build and dependency replay.
