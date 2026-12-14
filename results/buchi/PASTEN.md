# Finiteness at 27 via the marked projective line

This is a mathematical proof using OpenAI's Theorem A and the specialization
of Hector Pasten's method to quadratics. The formal supplement verifies the
transfer from polynomial finiteness. The geometric and height argument below
has **not** been formalized here. The kernel-checked
[existential theorem](lean/BuchiRoot.lean) takes [a different route](PROOF.md).

## The polynomial family

In [Pasten's manuscript](https://people.math.harvard.edu/~hpasten/preprints/PowJNT.pdf)
of December 19, 2012, see p. 1, Conjecture 1.4 on p. 2, Theorem 2.1 and
Corollary 2.2 on pp. 3–4, and §4 on pp. 19–26. The
[journal article](https://doi.org/10.1016/j.jnt.2013.03.001) appeared in 2013.
Theorem 2.1 is conditional on the bounded-degree truncated inequality
of Conjecture 1.4, restated as 4.6. Set $K=\mathbb Q$ and take degree
$n$ and multiplicity threshold $\mu$ both equal to 2. Its first formula
gives $2n^2+9n+1=27$ distinct marks, here $0,\ldots,26$. Its conclusion
is finiteness of the monic quadratics over $\mathbb Q$ with no repeated
irreducible factor and with all 27 values 2-powerful.

For $(x,a)\in B_{27}$ put $F(T)=T^2+2xT+x^2+a$. Its discriminant is
$\Delta=-4a\ne0$, so both the split and irreducible cases qualify.
Every positive prime valuation of a nonzero square is at least two.
Zero is allowed. Over $\mathbb Q$ the condition on positive valuations
is precisely the condition on the reduced numerator. The linear coefficient
recovers $x$, then the constant term recovers $a$. Thus finiteness of
Pasten's family implies finiteness of $B_{27}$. His Corollary 2.2 already
uses translation. If $K_0=|B_{27}|$, the $K_0+1$ distinct window starts
give length $27+K_0$. Finiteness alone gives no exclusion at 27.

See the checked [polynomial transfer](supplement/PastenSpecialization.lean)
and [conditional conclusion](supplement/Transfer.lean). In particular the
latter takes finiteness of the rational family as an explicit argument.

## Exact arithmetic input and direction of comparison

Use OpenAI's [Theorem A](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex#L222-L297),
whose existential version is
[OAI.NumberTheory.Vojta.truncated_height_inequality](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Vojta/Main.lean#L44-L65).
The [definitions](../../lean/OAI/NumberTheory/Vojta/Statements.lean#L167-L302)
specify the minimal field, normalized absolute logarithmic discriminant,
place count, metric model, and quantifier order. Theorems B and C about
general type and exceptional loci are unnecessary.

Here is the specialization giving Pasten's inequality over $\mathbb Q$.
Fix distinct rational marks $S$ of cardinality $q$, a degree bound $r\ge1$
and a real $\epsilon>0$. Take the integral smooth proper variety
$\mathbb P^1_{\mathbb Q}$ with reduced divisor $D$ of those marks.
At each mark its local equation is a uniformizer, so it has simple
normal crossings. The ample line bundle $\mathcal O(1)$ is big.
The canonical bundle has degree $-2$, giving
$K_{\mathbb P^1}+D\simeq\mathcal O(q-2)$ in line bundle notation.

* At $[z:1]$ the minimal field is $L=\mathbb Q(z)$, since any field
  of definition contains the affine coordinate. Put $m=[L:\mathbb Q]$.
  For $t\in S$ also $\mathbb Q(z-t)=L$. At ramified places a larger
  field could change the normalized truncated count.
* On the full integral projective model with the sup norm metric, the
  affine frame given by the second homogeneous coordinate contributes
  $\log\max(1,|\sigma z|)$ at each embedding. The finite terms come from
  clearing the poles to make the two coordinates primitive locally.
  Use the other frame at infinity. This gives the absolute logarithmic
  height $h(z)$, and tensor powers give $(q-2)h(z)$, up to bounded
  differences. The product formula gives Pasten's zero-side convention
  for nonzero $z$, with $h(0)=0$. The norm of the different is
  $|\operatorname{disc}L|$, giving the field term with divisor $m$.
* For counting, use the projective line over the integers with the
  finitely many primes of denominators or collisions inverted. For integral
  marks in $[0,26]$ we may omit $p\le26$. At a remaining place $w$ a hit
  of the union of the sections requires reduction to a finite mark.
  Thus $z$ is integral there and $\operatorname{ord}_w(z-t)>0$ for some
  $t$. Each place is counted once. Consequently the theorem's count is
  **at most** the sum over $t$ of
  $$N^{(1)}(z-t)=\frac1m\sum_{w:\,\operatorname{ord}_w(z-t)>0}\log Nw,$$
  where $Nw$ is the size of the residue field. Restoring the omitted
  primes on the right only increases it. Above any one $p$ the normalized
  total weight per mark is at most $\log p$, since $\sum_{w\mid p}f_w\le m$
  for the residue degrees $f_w$.

The proper closed exceptional set contains $D$ and has finitely many
geometric points. After choosing the two heights, one constant works
off this set for every point with $m\le r$. Increase it by the maximum
positive defect at the finitely many remaining eligible affine points
outside $S$. This must be done **before pairing roots**. A single
exceptional rational root could otherwise have infinitely many partners.
We obtain, uniformly in $L$ and in $z\notin S$ of degree at most $r$,

$$
(q-2-\epsilon)h(z)
\le \frac{\log|\operatorname{disc}L|}{m}
    +\sum_{t\in S}N^{(1)}(z-t)+C(S,r,\epsilon).
$$

This supplies Conjecture 1.4 over $\mathbb Q$ for the application of
Theorem 2.1. The following calculation also gives the integer case
directly with much less input.

## A direct check for the two roots

A quadratic has at most two zero values among the 27 marks. Choose
**any 25 nonzero evaluations** as in Pasten's Lemma 4.8. Take the maximum
of the constants for all such 25-element subsets. Use $r=2$ and
$\epsilon=1$ in the preceding display.

Let $\alpha,\beta$ be the distinct roots. They are algebraic integers,
$\mathbb Q(\alpha)=\mathbb Q(\beta)=L$, and
$\Delta=(\alpha-\beta)^2$. With $H=h(\alpha)+h(\beta)$, the split
case and the conjugate case both give, in any one complex embedding,

$$
H=\log\max(1,|\alpha|)+\log\max(1,|\beta|),\qquad
\log|\Delta|\le 2H+\log 4,\qquad
\log|F(t)|\le H+2\log 27.
$$

The **sum** of the two field terms is at most $\log|\Delta|$.
In the split case both are zero. In degree two each term is half the
log absolute field discriminant, and the discriminant of the order
$\mathbb Z[\alpha]$ is the field discriminant times the squared index.

Fix a mark $t$ in the selected subset. At $w\mid p$ with $p\nmid\Delta$,
at most one root can reduce to $t$, since otherwise the difference would
vanish there. Any positive order is at least two, because the product
$(t-\alpha)(t-\beta)=F(t)$ is a nonzero integer square. The two truncated
indicators together cost at most half the full order of $F(t)$. Summing
with weights $\log Nw/m$ costs at most $\frac12\log|F(t)|$.

At primes $p\mid\Delta$ with $p>26$, each root can hit at most one of the
marks at each place, so the two roots together over **all marks** cost
at most $2\log p$. The finitely many smaller primes cost $O(1)$ uniformly
in $L$ even if marks collide. Hence

$$
\sum_{z\in\{\alpha,\beta\}}\sum_{t\in S}N^{(1)}(z-t)
  \le \tfrac{25}{2}H+2\log|\Delta|+O(1).
$$

Adding the two marked-line inequalities gives

$$
22H\le \tfrac{25}{2}H+3\log|\Delta|+O(1)
     \le (\tfrac{25}{2}+6)H+O(1).
$$

The margin is $7/2$. Both root moduli are bounded, and therefore so are
the integer coefficients. This proves finiteness of $B_{27}$. Pasten's
general estimates in (8), Lemmas 4.9 and 4.11 and pp. 25–26 leave
$25/2-12-\epsilon=1/2-\epsilon$ instead, requiring a smaller tolerance
there, for example $1/3$.

## Dependencies and the remaining formal step

Theorem A passes through
[Geometry.truncatedInequality](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Vojta/Geometry/HeightAndFiniteness.lean#L24-L25)
and [closedPointTruncatedBound](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Vojta/Geometry/TruncatedBound.lean#L17-L18).
The [rational reduction](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Vojta/Geometry/RationalReduction.lean#L26-L34)
combines the differential isometry, arithmetic limit, tensor principle,
bounded-degree Jacobian estimate, and height, counting and chart comparisons.
The [integer Jacobian bound](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Vojta/Geometry/Jacobian/IntegerBound.lean#L21-L25)
uses Witt transitions, long jets and an ABC finite obstruction.
This is a source audit. The separate geometric theorem was outside the
646-module local selection and was not replayed in this run.

For the direct calculation the missing deep Lean input can be restricted
to the displayed marked-line inequality for **algebraic integers of degree
at most two**, with $q=25$, $S\subseteq\{0,\ldots,26\}$ and $\epsilon=1$.
A formal derivation via Theorem A needs the projective-line construction,
normal crossings and log canonical bundle, the two Weil representatives,
the proper counting model, minimal fields, the local hit comparison and
finite exceptional-set argument. It also needs the elementary valuation,
order index and height estimates above. Alternatively OpenAI's
[sharp higher ABC](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Vojta/Unbounded/SharpHigherAbc.lean#L8-L25)
at $n=2$ has exceptional polynomial 1 and a relative ramification charge.
A [Belyi reduction](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Vojta/Unbounded/BelyiPolynomial.lean#L268-L298)
would still require those additional imports and local height and ramification
comparisons. Simply applying the local linear forms bound in $L$ leaves
an unknown multiple of the varying discriminant via its
[field cost](../../lean/OAI/NumberTheory/Vojta/Unbounded/FieldTerms.lean).
This is why the formal proof of the requested existential stays over
$\mathbb Q$ throughout.
