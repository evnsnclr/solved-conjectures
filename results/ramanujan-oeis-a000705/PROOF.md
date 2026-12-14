# Why every multiplier is prime

[PDF](proof/prime-ratios.pdf) · [Lean root](lean/RamanujanOEIS.lean) · [Credits](lean/CREDITS.md)

Write $F_s(k)=d(k)/k^s$, where $d(k)$ counts positive divisors. Let $S$
be the set of positive integers maximizing $F_s$ over all positive
integers for **some** real $s>0$. Every tied maximizer qualifies.

**Claim.** If $m<n$ belong to $S$ and no element of $S$ lies strictly
between them, then $n=pm$ for a prime $p$.

## 1. Both endpoints win at a common exponent

Choose witnesses $\alpha$ for $m$ and $\beta$ for $n$. With
$L_s(k)=\log d(k)-s\log k$, the two endpoint scores agree at

$$
t=\frac{\log d(n)-\log d(m)}{\log n-\log m}.
$$

The denominator is positive. Comparing the endpoints at their own
witnesses gives $0<\beta\le t\le\alpha$. For $1\le k\le m$,

$$
L_t(k)-L_t(m)=L_\alpha(k)-L_\alpha(m)+(\alpha-t)\log(k/m)\le0.
$$

For $k\ge n$ the analogous difference at $n$ is
$L_\beta(k)-L_\beta(n)+(\beta-t)\log(k/n)\le0$.
A maximum on $1,\ldots,n$ is therefore a global maximum. Its index
belongs to $S$ and so lies outside the open interval $(m,n)$. By the
two inequalities its score cannot exceed the common endpoint score.
Both endpoints win at $t$. This is the [common exponent argument in R1](lean/OEIS/Reduction.lean).

## 2. Different valuations force exact equalities

Let $x=p^e y$ be a winner with $p\nmid y$. Since $d(x)=(e+1)d(y)$,
comparison with $px$ gives $p^t\ge 1+1/(e+1)$. For $e>0$, comparison
with $x/p$ gives $p^t\le1+1/e$.

If the valuations of $m$ and $n$ at $p$ are different, write them
in increasing order as $u<v$. Applying the bounds to both winners gives

$$
1+\frac1{u+1}\le p^t\le1+\frac1v\le1+\frac1{u+1}.
$$

Consequently $v=u+1$ and $p^t=(v+1)/v$. This [H1 argument](lean/OEIS/H1.lean)
allows changes in either direction. It assumes no divisibility between the winners.

## 3. Two different primes cannot change together

If two distinct primes $p,q$ changed, there would be positive integers
$a,b$ with

$$
p^t=\frac{a+1}{a},\qquad q^t=\frac{b+1}{b}.
$$

Both values are rational. The [Alaoglu–Erdős theorem](lean/AlaogluErdos.lean)
gives $t\in\mathbb Z$. Positivity now gives $t\ge1$. Thus

$$
2\le p\le p^t\le2,\qquad 2\le q\le q^t\le2,
$$

forcing $p=q=2$. This contradiction proves [H2](lean/Threshold.lean).
Since $m\ne n$, at least one valuation changes. Exactly one changes
by one, and $m<n$ fixes the direction. Unique factorization gives $n=pm$.

The [two-prime proof](../alaoglu-erdos/PROOF.md) uses four exponentials
for irrational $t$. For rational $t=r/s$ with $s>0$, the usual valuation
on nonzero rationals gives $s\,v_p(p^t)=v_p(p^r)=r$. Even one rational
power then forces $t$ to be an integer. A single rational threshold
really occurs at $p=2$, $a=1$, $t=1$.

## 4. Recovering the OEIS sequence

[A002201](https://oeis.org/A002201) restricts both candidates and
competitors to integers greater than 1. Its set is exactly $S$ with
1 removed. Restricting a global maximum gives one inclusion. Conversely,
if a restricted winner has witness $s\le1$, its score is at least
$F_s(2)=2^{1-s}\ge1=F_s(1)$. If $s>1$, every $k>2$ satisfies
$F_s(k)\le k^{1-s}<2^{1-s}=F_s(2)$ because $d(k)\le k$. The only
possible winner is then 2, which wins on the full domain at $s=1$.

The [finite product construction](lean/OEIS/Existence.lean) proves
infinitude. Start with $N_0=1$ and enumerate A002201 in increasing
order as $N_1,N_2,\ldots$. Since $N_1=2$ and removing 1 leaves
adjacency above 1 unchanged, every $a_i=N_i/N_{i-1}$ is prime.
The identities $N_j=\prod_{i=1}^j a_i$ uniquely determine
[OEIS A000705](https://oeis.org/A000705). The [indexed proof](lean/Sequence.lean)
and [uniqueness proof](lean/Prefix.lean) include the first multiplier.
