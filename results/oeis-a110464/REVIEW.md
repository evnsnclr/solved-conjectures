# Independent adversarial review

**Verdict, 14 December 2026.** I found no mathematical gap or change to the
target in the standalone proof or its [written argument](PROOF.md).
I am the designated Codex reviewer. I saw the user's proposed route and
setup status, then wrote [Reference.lean](lean/Reference.lean) before
seeing solution or reduction files. I authored no solution, checker or
source survey. I ran the [text check](check_target.py) on the pinned input.
The expansion written by a different specialist matched all three instances
after renaming binders and expanding dot notation. That specialist supplied
the nonauthor check on my reference.

## Correspondence and attempts to break the proof

- I matched the captured statement's Git blob to the [pinned file](https://github.com/lefttosolve2/open-math-agents/blob/f91bae8ae1e93fc2b4fac5a65a9aaa2bc54c29cd/statements/oeis-a110464.lean#L22-L34)
  metadata and compared its predicate and root signature verbatim with
  [Definition](lean/Definition.lean#L9-L12) and [OddCA](lean/OddCA.lean#L89-L93).
  Both endpoints get their own positive real witnesses. Every intervening
  natural is excluded from winning at **any** such witness. [Compare](lean/Compare.lean#L11-L16)
  tests definitional equality of the theorem's inferred type to the fully
  expanded proposition and assigns the proof directly.
- [Support](lean/Support.lean#L33-L87) obtains a positive crossing slope
  between the witness slopes. Decreasing the left slope protects against
  smaller indices, increasing the right slope against larger ones. Thus a
  maximum on the finite prefix is global. Any strict improvement forces
  an interior winner, contradicting the gap. [Indexing](lean/Support.lean#L89-L136)
  starts at 1, representing 3, and the log height subtracts exactly one
  log of the integer.
- Including 1 unconditionally fails. At ε = 3 the score at 3 is 4/81,
  above 1/25, the upper bound for all eligible competitors ≥ 5, yet below
  both 1 and the score 3/16 at 2. [Endpoint](lean/Endpoint.lean#L21-L44)
  is a separate diagnostic. [OddDomain](lean/OddDomain.lean#L34-L82)
  applies only above 3. A score below one lets a nontrivial coprime
  complement beat its product. For a pure prime power the prime's score
  would also be below one, forcing strict decay and exponent one. Then
  3 beats that larger prime. [Both comparisons](lean/OddCA.lean#L39-L51)
  follow through the larger winner, even when the smaller is 3.
- Replacing one odd prime power preserves parity and allows exponent
  zero, even if the new number is 1. For the first nonpositive
  [successive difference](lean/CAFormula.lean#L105-L177) at exponent $A$,
  equality can occur only there, including when $A=0$. A tie makes
  $p^\varepsilon=1+1/(p\sigma(p^A))$ rational and $p^{1+\varepsilon}\le p+1<p^2$.
  [Two distinct ties](lean/OddCA.lean#L18-L29) would force an integer in
  $(0,1)$. Without assuming divisibility, absence of any increase would
  give reverse divisibility. One increase therefore occurs, by one.
  Every other odd prime is fixed and 2 divides neither number.

## Sources and trust limits

I checked the captured sources behind [SOURCES](SOURCES.md).
[A110464 v20](https://oeis.org/history/view?seq=A110464&v=20) restricts
[A004490 v108](https://oeis.org/history/view?seq=A004490&v=108) to odd
primes. The first of the 65 matching product factors is 3, whereas the first
internal ratio is 5. The dependent tables only test indexing.
[Washington–Yang, Definition 2.1](https://arxiv.org/pdf/2008.04787v1#page=3)
require strict comparison with smaller competitors.
[Caveney–Nicolas–Sondow §5.3](https://arxiv.org/pdf/1112.6010v2#page=19)
include 1. [The proposed R1](https://github.com/lefttosolve2/open-math-agents/blob/48dabcb16f6eb2ed65311351d4cabb90f1441275/reductions/oeis-a110464.R1.lean#L19-L64)
has four premises. None of these variants or conditional results is used
as the root. I checked Gallium71's lemma verbatim, the selected source
blobs from kimihiro64 and Sky against the captured trees, the senamakel
port headers and both retained notices.

The [two-prime proof](../alaoglu-erdos/lean/AlaogluErdos.lean#L9-L14)
supplies both of [its reduction's premises](../alaoglu-erdos/lean/AE/Reduction.lean#L32-L39).
It uses [ordinary four exponentials](../alaoglu-erdos/lean/AE/FourExponentials.lean#L31-L35)
on the independent pairs of prime logarithms and $(1,\varepsilon)$ in the irrational
case, then [prime valuation after clearing denominators](../alaoglu-erdos/lean/AE/Original.lean)
in the rational case. I inspected the interface and reduction. I did
not manually rederive the 800-module upstream proof.

## Verification evidence

I reconciled the [receipt](evidence/receipt.json) and [verification account](VERIFY.md)
with the producer's retained outputs. I ran no builds or kernel replays.
Both checkers used build `5474223c7bc444b39ee84e0684d4ebbc`. Its 15 stage
records, logs, 22 input digests and 22 application artifacts matched.
The three compact text files match the originals with the two documented
formatting changes. I found no unexplained mismatch.

- [Lean](evidence/lean.txt) replayed 132,936 declarations reached through
  types and bodies plus 1,577 support declarations from an empty kernel
  at trust level zero. I checked every inventory row for a unique name,
  parent order and safety flags. There were zero extras. The only axioms
  were `propext`, `Classical.choice` and `Quot.sound`. The root reached
  both premises of the two-prime proof. The diagnostic, reference and
  comparison modules were absent.
- [Nanoda](evidence/nanoda.txt) reported 134,513 declarations without
  errors. Both pipeline stages had two zero exit codes. I checked the
  tool and compressed-stream digests, axiom settings and printed target.
  The first [comparison](compare_export.py) failed its final hash recheck
  and emitted no pass. The retry corrected only the path conversion.
  Both term tables had identical digests. I matched every name and kind
  in the retry's retained table to Lean's inventory. I did not regenerate
  that table. This comparison alone cannot certify proof bodies.
- I matched all 3,850 module paths to the [origin inventory](origins.py)
  of 11,532 files and checked the seven tree snapshots and the 800
  selected OpenAI blob IDs. Of those modules, 597 contribute declarations
  to the root. The producer checked library source blobs and object hashes.
  This review relies on stable caches, installed tools and the exporter.
  Matching sources cannot establish how prebuilt objects were compiled.

The [pinned LTS import rule](https://github.com/lefttosolve2/open-math-agents/blob/f91bae8ae1e93fc2b4fac5a65a9aaa2bc54c29cd/tools/lint.py#L885-L895)
requires the assigned import first and only Mathlib imports afterward.
[OddCA](lean/OddCA.lean#L1-L3) imports three local modules and supplies
`main` itself. It cannot be submitted unchanged as the requested
`OMA.solution`. Standalone Lean 4.34.1 verification does not establish
Lean 4.33.1 compatibility. No LTS checker or submission ran.
