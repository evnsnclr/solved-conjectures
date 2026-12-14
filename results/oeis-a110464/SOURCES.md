# A110464 sources and contributions

## The precise question

T. D. Noe’s [A110464, revision 20](https://oeis.org/history/view?seq=A110464&v=20)
asks the prime-ratio question for odd primes. Jonathan Sondow clarified its
wording in 2011. [A004490, revision 108](https://oeis.org/history/view?seq=A004490&v=108)
uses weak comparison over integers greater than one. Restricting candidates
and competitors to odd integers gives the
[Left to Solve statement](https://github.com/lefttosolve2/open-math-agents/blob/f91bae8ae1e93fc2b4fac5a65a9aaa2bc54c29cd/statements/oeis-a110464.lean#L22-L34)
by Sudharsan Rajendiran (@SudharsanAnimations, [original commit with Claude Opus 5.5 credit](https://github.com/lefttosolve2/open-math-agents/commit/6f983feface865a19a9b3d8bc2784636e5b2bc86)).
Each witness may be a different positive real. The gap excludes every
intermediate winner at **any** such exponent. The [definition](lean/Definition.lean)
retains the predicate, and [the proof](lean/OddCA.lean) replaces the placeholder.

[A110465](https://oeis.org/A110465) starts with the initial factor 3.
The first ratio within A110464 is 15/3. A check of the [65 products](https://oeis.org/A110464/b110464.txt)
against the [65 factors](https://oeis.org/A110465/b110465.txt) confirms this
indexing. Amiram Eldar calculated the product table from the factors, so this
provides no independent evidence of maximality.

## Mathematical precedents and limits

- Alaoglu and Erdős, [1944, p. 449](https://users.renyi.hu/~p_erdos/1944-03.pdf#page=3)
  and [Theorem 10 and discussion, p. 455](https://users.renyi.hu/~p_erdos/1944-03.pdf#page=9),
  link rational powers of **distinct** primes to changes of the optimal
  exponents in the ordinary problem. Their brackets use the greatest integer
  strictly below the argument. [Erdős and Nicolas, Proposition 4(c,d), p. 70](https://users.renyi.hu/~p_erdos/1975-37.pdf#page=6)
  distinguish disjoint thresholds from four simultaneous winners. The
  corrections on pp. 67–68 and the [OEIS-linked errata](http://upforthecount.com/math/errata.html)
  concern other assertions or table entries.
- Caveney, Nicolas and Sondow, [§5.3 before Theorem 8, p. 19](https://arxiv.org/pdf/1112.6010v2#page=19),
  define weak maximizers relative to a prime set and describe projection
  onto those primes. With 2 omitted this still includes 1. Their
  [§2, equations (9)–(11)](https://arxiv.org/pdf/1112.6010v2#page=8)
  discuss simultaneous thresholds. Removing 2 from a factorization alone
  does not settle adjacency or the excluded competitor.
- Washington and Yang, [Definition 2.1 and Lemma 2.2](https://arxiv.org/pdf/2008.04787v1#page=3),
  require strict comparison against smaller odd competitors. The lemma
  restricts the odd parameter to at most $\log_3 4-1$. We avoid using its
  floor formula at ties. [§6, equation (6.1)](https://arxiv.org/pdf/2008.04787v1#page=22)
  gives the thresholds and reports a finite observation about multiple winners.
- Yi Yu’s December 3, 2026 AI-assisted notes concern ordinary
  [runs of prime quotients](https://zenodo.org/records/24803907)
  and a [bound on coincidences](https://zenodo.org/records/24803903).
  Neither theorem excludes a single collision. These are author reports.

## Lean sources and changes

1. [@Gallium71’s R1](https://github.com/lefttosolve2/open-math-agents/pull/33999)
   supplies the [general support lemma](../ramanujan-oeis-a000705/lean/OEIS/Reduction.lean#L7-L76)
   in this collection at `829a76b2ed73547e0b6a92ddf9e15b241ad7a32f`.
   [Support.lean](lean/Support.lean) reuses that proof and represents odd
   competitors by $2i+1$ for $i\ge1$, with height $\log(\sigma(k)/k)$.
2. Sky (@ChironTheCentaur, with Claude assistance) gave
   [the prime-power classification and tie lemmas](https://github.com/ChironTheCentaur/rh-lab-ca-maximizers/blob/c6a54b714ff3f12a34f9a34289f0bbeda3b7588d/CARatiosFC/Local.lean#L149-L295).
   Sky’s [four-winner bound](https://github.com/ChironTheCentaur/rh-lab-ca-maximizers/blob/c6a54b714ff3f12a34f9a34289f0bbeda3b7588d/CARatiosFC/Maximizers.lean#L158-L162)
   and [prime-or-semiprime ratio](https://github.com/ChironTheCentaur/rh-lab-ca-maximizers/blob/c6a54b714ff3f12a34f9a34289f0bbeda3b7588d/CARatiosFC/Ratio.lean#L188-L193)
   use Carlo Perassi’s six-exponentials formalization. The latter ratio
   uses [strict comparison with smaller integers including 1](https://github.com/ChironTheCentaur/rh-lab-ca-maximizers/blob/c6a54b714ff3f12a34f9a34289f0bbeda3b7588d/CARatiosFC/Defs.lean#L32-L43).
   Neither theorem enters the odd proof.
3. [@senamakel ported Sky’s code](https://github.com/lefttosolve2/open-math-agents/blob/11c0371472634b423843126e682338bed473c4bc/proofs/ColossallyAbundantNumber.alaoglu_erdos_prime_or_semiprime_ratio.lean#L4-L18)
   from [eabb617](https://github.com/ChironTheCentaur/rh-lab-ca-maximizers/blob/eabb6173b6271ce4b6ca91c92caab5adb5d44060/CARatiosFC/Local.lean).
   @kimihiro64 [selected the arithmetic](https://github.com/kimihiro64/alaoglu-erdos-lean/blob/54e2ba752ca1be47580d781b77fc6920b65b4584/CAFormula.lean#L15-L38)
   and supplied [a complete ordinary prime-ratio argument](https://github.com/kimihiro64/alaoglu-erdos-lean/blob/54e2ba752ca1be47580d781b77fc6920b65b4584/RatioFinal.lean#L8-L11)
   for [all maximizers over integers greater than one](https://github.com/kimihiro64/alaoglu-erdos-lean/blob/54e2ba752ca1be47580d781b77fc6920b65b4584/Crossing.lean#L15-L22).
   [CAFormula.lean](lean/CAFormula.lean) retains the one-prime machinery.
   [OddDomain.lean](lean/OddDomain.lean) adapts [Gain](https://github.com/kimihiro64/alaoglu-erdos-lean/blob/54e2ba752ca1be47580d781b77fc6920b65b4584/Gain.lean#L34)
   and [prime replacement](https://github.com/kimihiro64/alaoglu-erdos-lean/blob/54e2ba752ca1be47580d781b77fc6920b65b4584/CAFormula.lean#L288-L305)
   to the cutoff 3 and proves parity of competitors. [OddCA.lean](lean/OddCA.lean)
   adapts [RatioBridge](https://github.com/kimihiro64/alaoglu-erdos-lean/blob/54e2ba752ca1be47580d781b77fc6920b65b4584/RatioBridge.lean#L14)
   with the exponent of 2 fixed at zero.
4. The [two-prime theorem](../alaoglu-erdos/lean/AlaogluErdos.lean#L9-L14)
   uses Evan Sinclair Smith’s integration with Codex of @LordMike’s
   reduction, @ppleskov’s rational step and [OpenAI’s ordinary four-exponentials theorem](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Exponential/FourExponentials.lean#L31-L34).
   See [full attribution and source changes](../alaoglu-erdos/SOURCES.md),
   [Lagarias, p. 5, footnote 2](https://arxiv.org/pdf/math/0008177v2#page=5)
   for the substitution, and [Sutherland’s upstream checks](https://math.mit.edu/~drew/schanuel/#FourExponentials).
   Two prime ties make both powers at $\varepsilon$ rational, forcing an
   integer in $(0,1)$. The upstream checks cover a separate theorem.

## Earlier attempts and search scope

In the [agent brief](https://lefttosolve.com/p/oeis-a110464/agent.txt) captured
December 14, 2026 at 05:07 UTC, @jwiedeman, @perturbedmuffin and @phigrosgame
identify the two-prime obstruction. [@survexman’s proposed R1](https://github.com/lefttosolve2/open-math-agents/blob/48dabcb16f6eb2ed65311351d4cabb90f1441275/reductions/oeis-a110464.R1.lean#L19-L64)
([PR 246857](https://github.com/lefttosolve2/open-math-agents/pull/246857), open at capture)
derives the root assuming no shared threshold, sufficiency and necessity
conditions, and monotone ratios. Its hypotheses remain premises in that file.
The present argument bypasses that reduction.

The search on December 14 covered [OEIS history](https://oeis.org/history?seq=A110464),
linked references, web and preprint searches, GitHub issues, repositories and
indexed Lean code, [Palomar](https://data.palomar-registry.org/api/v1/results?q=A110464)
and [Zenodo](https://zenodo.org/search?q=A110464). Terms included the sequence
numbers, `OddlyCA`, odd and oddly colossally abundant, and Alaoglu–Erdős.
No exact odd proof or refutation surfaced. GitHub code search missed even
the known statement. The arXiv search API was rate limited and the
Washington–Yang journal page unavailable, so the cited version is the
preprint. No priority claim or independent replay of the two outside
repositories follows from this source inspection.
