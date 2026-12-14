# Szpiro’s discriminant inequality over ℚ

[Root theorem](lean/Root.lean) · [Verification and commands](VERIFY.md) ·
[Statement comparison](CORRESPONDENCE.md) · [Literature](SOURCES.md) ·
[Internal review](REVIEW.md) · [Credits](NOTICE)

This formalization proves the [Left to Solve statement](https://github.com/lefttosolve2/open-math-agents/blob/2c7498d1b0883f7ed84e574669756e58e53cd50f/statements/wp-szpiro-s-conjecture.lean)
`OMA.S_wp_szpiro_s_conjecture.main` from OpenAI's proved
[integer abc theorem](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ABC/Main.lean#L46-L57).
It follows [Oesterlé's exposition of Hindry's argument](https://www.numdam.org/article/SB_1987-1988__30__165_0.pdf#page=7).
The main local issue is controlling a common divisor when both invariants vanish
modulo a bad prime. The proof allows extra powers of 6 at the two small primes.

## Statement

Given any real $\varepsilon>0$, there is a real $C>0$ such that for **every**
integral Weierstrass equation $W$ with $\Delta\ne0$ minimal over $\mathbb Z_p$
for every prime $p$,

$$
 |\Delta|\le C N^{6+\varepsilon},\qquad
 N=\prod_{p\mid |\Delta|}p^{n_p}.
$$

Here $n_p=1$ for multiplicative reduction, $2$ otherwise at a bad prime,
and $0$ at good primes. This is the exact [product in Lean](lean/Conductor.lean).
An independent [calculation](lean/ConductorCheck.lean) proves that on minimal
models the exponent at a bad prime is two precisely when $p\mid c_4$.
Classically the actual conductor $f$ satisfies $N\mid f\mid1728N$.
The [correspondence note](CORRESPONDENCE.md) separates this conventional
interpretation from the Lean result about $N$.

## Proof

Put $X=|c_4|$, $Y=|c_6|$, $A=X^3$, $B=Y^2$, $D=1728|\Delta|$, and
$H=\max(A,B,D)$. The identity $c_4^3-c_6^2=1728\Delta$ makes one of
$A,B,D$ the sum of the other two, regardless of signs.

### A uniform local test

Fix $p$ and put $e=v_p(6)$ and $t=p^{e+1}$. Suppose $t^4\mid X$ and
$t^6\mid Y$. Over $\mathbb Q_p$ pass to short form and scale by $u=t/6$.
The new coefficients are $-27c_4/t^4$ and $-54c_6/t^6$, hence integral.
Its discriminant is $(6/t)^{12}\Delta$, of strictly smaller order.
This contradicts minimality. [Minimal.lean](lean/Minimal.lean) proves this
using the multiplicative valuation in Mathlib and the integrality of the
reciprocal scale forced by minimality. In particular, the argument works
when either invariant is zero.

Let $g>0$ divide each of $A,B,D$, and write $r=v_p(g)$. The local test gives

$$
 r\le 12e+10.
$$

Indeed, at least one of $v_p(X)\le4(e+1)-1$ and $v_p(Y)\le6(e+1)-1$
holds, interpreting order at zero as infinity here only. The Lean proof
handles zero by divisibility. If $e=0$ and $r>0$, then $p\mid\Delta$ and
$p\mid c_4$, so $n_p\ge2$. Consequently $r\le22e+5n_p$ for every $p$ and

$$
 g\mid6^{22}N^5.
$$

If $XY=0$, the nonzero entry among $A,B$ equals $D$. Take $g=D$ to obtain
$|\Delta|\le6^{22}N^5$. This completes the exceptional case, since $N\ge1$.

### A radical estimate including the common divisor

Now assume $XY>0$. For **any** $m\mid ABD$ put $R=\operatorname{rad}(m)$,
the product of its distinct prime factors. [Content.lean](lean/Content.lean)
establishes the following divisibility directly with the truncated conductor.

$$
 gR\mid6^4XYN.
$$

To see it, write $a=v_p(X)$, $b=v_p(Y)$, $q=v_p(R)\le1$.
We have $3a\ge r$ and $2b\ge r$. Thus
$r+q-a-b\le r/6+1\le2e+8/3$. By integrality the excess is at most
$2e+2$. For $e\ge1$ this is at most $4e$. For $e=0$ and $r>0$ the
excess is covered by $n_p\ge2$. For $e=r=0$ only $q=1$ needs attention.
Then $p\mid m\mid ABD$ and $p\nmid1728$, so $p$ divides $X$, $Y$ or
$\Delta$. In every case $a+b+n_p\ge1$. This proves the claimed inequality
of exponents. It uses no upper bound on $v_p(\Delta)$ in the general case.

The slack at the small primes matters. For $y^2=x^3-756x+432$ the primitive
sum is $1+342=343$, $R=798$, $g=2^{18}3^{12}$ and $N=684$.
Here $gR=12XYN$. Thus simply substituting $N$ in the full-conductor
estimate with multiplier 6 would fail. See the [review](REVIEW.md).

### Uniformity and exponents

For a prescribed $\varepsilon>0$ set $\delta=\varepsilon/(36+5\varepsilon)$.
Take the largest entry as the sum, let $g$ be the gcd of the two summands,
and divide the sum by $g$. This gives $a'+b'=c'$ in positive, pairwise
coprime naturals. Put $m=a'b'c'$, which divides $ABD$. Let $K$ be the
maximum of one and the constant from abc at $\delta$.
[Triple.lean](lean/Triple.lean) handles all three orders and gives the first inequality below. The divisibility
estimate and `Root.lean`’s `absorb` lemma give the second.

$$
 H=gc'\le K(gR)^{1+\delta}
 \le L(XYN)^{1+\delta},\qquad L=K(6^4)^{1+\delta}.
$$

Here $g\le g^{1+\delta}$ since $g\ge1$. Moreover $XY\le H^{5/6}$.
Set $T=1+5(6+\varepsilon)/6$, so $(1+\delta)T=6+\varepsilon$.
Raising to $T$ gives

$$
 H^T\le L^T H^{T-1} N^{6+\varepsilon}.
$$

Cancel $H^{T-1}>0$ and use $|\Delta|\le H$.
[Optimize.lean](lean/Optimize.lean) performs this calculation with real powers.
[Root.lean](lean/Root.lean) chooses $C=\max(L^T,6^{22})$ **before** the curve.
The constant depends only on $\varepsilon$. The argument includes $N=1$.
