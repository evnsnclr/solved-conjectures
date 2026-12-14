# A110464 · Prime ratios of consecutive oddly colossally abundant numbers

[Lean theorem](lean/OddCA.lean#L89-L93) · [Proof](PROOF.md) · [Verification](VERIFY.md) · [Credits](SOURCES.md) · [Independent review](REVIEW.md)

**Theorem.** Keep each odd integer $m>1$ for which some real
$\varepsilon>0$ makes $\sigma(m)/m^{1+\varepsilon}$ maximal among
all odd integers greater than one. Keep every maximizer at ties.
If $m<n$ are consecutive among the integers kept, then $n=pm$ for
a prime $p$.

This is the complete [Left to Solve target](https://github.com/lefttosolve2/open-math-agents/blob/f91bae8ae1e93fc2b4fac5a65a9aaa2bc54c29cd/statements/oeis-a110464.lean#L22-L34)
for [OEIS A110464](https://oeis.org/A110464). The first listed terms
are $3,15,45$, giving ratios $5,3$. The two witnesses in the definition
can differ. The [common support lemma](lean/Support.lean) proves that
some single positive parameter works for both endpoints.

The first endpoint matters. At $\varepsilon=3$ the [winner 3](lean/Endpoint.lean)
loses to 1. At the shared parameter the [larger winner](lean/OddDomain.lean)
is greater than 3 and must dominate 1. Both endpoints can then be tested
by changing any one odd prime exponent, including removing it entirely.
Two primes changing together would force that shared parameter to be an
integer strictly between 0 and 1 by the [rational prime-powers theorem](../alaoglu-erdos/).
Thus exactly one prime exponent increases, by one.

## Checks

Lean replay from an empty kernel and Nanoda each checked **134,513**
declarations. Only `propext`, `Classical.choice` and `Quot.sound` occurred
as axioms. The [verification record](VERIFY.md) gives the commands, trust
limits and [machine-readable receipt](evidence/receipt.json).

## Scope and credit

This standalone development uses Lean 4.34.1. The proof module
defines the exact root directly. The [reference](lean/Reference.lean) and
[comparison](lean/Compare.lean) are separate. The file layout and imports
do not meet the pinned LTS submission format. There has been no LTS submission or external peer review. We make no priority claim.

Evan Sinclair Smith directed this investigation with OpenAI Codex.
Four specialist agents handled sources, support and the endpoint test,
verification, and adversarial review. The collection also acknowledges
Anthropic Claude Code. Sudharsan Rajendiran stated the LTS target.
The proof adapts work by @Gallium71, @kimihiro64, Sky (@ChironTheCentaur)
and @senamakel. It uses the collection’s earlier integration of @LordMike,
@ppleskov and OpenAI’s four-exponentials proof. See [source mappings](SOURCES.md)
and [notices](NOTICE) for details.
