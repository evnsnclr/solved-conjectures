# Prime ratios between consecutive oddly colossally abundant numbers

For $e>0$ and a positive integer $k$, put

$$
G_e(k)=\frac{\sigma(k)}{k^{1+e}},\qquad
\sigma(k)=\sum_{d\mid k}d.
$$

Let $D=\{3,5,7,\ldots\}$. Keep $k\in D$ if it maximizes $G_e$ on $D$
for some $e>0$. Keep **all** maximizers at a tie.

**Theorem.** Suppose $m<n$ are kept and no integer strictly between them
is kept. Then $n=pm$ for a prime $p$.

## 1. The endpoints win together

This step uses [Gallium71’s support argument](lean/Support.lean), with
$k=2i+1$ and $i\ge1$. Set $B_k=\log k$ and $A_k=\log\sigma(k)-\log k$.
Maximizing $G_e$ is equivalent to maximizing
$L_e(k)=A_k-eB_k$ since the scores are positive.

Take positive witnesses $\alpha$ for $m$ and $\beta$ for $n$. Comparing
the two scores at each witness gives

$$
0<\beta\le t=\frac{A_n-A_m}{B_n-B_m}\le\alpha,
\qquad L_t(m)=L_t(n).
$$

For $k\le m$ in $D$,
$L_t(k)-L_t(m)=L_\alpha(k)-L_\alpha(m)+(\alpha-t)(B_k-B_m)\le0$.
For $k\ge n$ the same calculation with $\beta,n$ gives
$L_t(k)\le L_t(n)$. If a point beat the endpoints, a maximum over the
finite set $D\cap[3,n]$ would then beat them and be a global winner on
$D$ strictly between them. That contradicts the gap assumption.
Hence both endpoints maximize at the same **positive** $t$.

## 2. Why 1 can be compared at this particular parameter

One cannot freely add 1 to the domain. For example,
$G_3(3)=4/81<1=G_3(1)$, yet for $k\ge5$ the elementary bound
$\sigma(k)\le k^2$ gives $G_3(k)\le1/25<4/81$.
Thus 3 really is the first eligible winner. Lean checks this
[example separately](lean/Endpoint.lean).

We [adapt kimihiro64’s extension argument](lean/OddDomain.lean).
Write $G=G_t$. It is multiplicative on coprime factors. Suppose
$G(n)<1$. Pick a prime $p\mid n$ and write $n=p^a u$ with $a\ge1$
and $p\nmid u$. All factors are odd. If $u>1$, then
$G(p^a)\le G(n)<1$, whence $G(n)=G(p^a)G(u)<G(u)$, a contradiction.
So $n=p^a$.

For a prime $p$ put $S_b=\sigma(p^b)$ and $\delta=p^{1+t}-p>0$.
The recurrence $S_{b+1}=pS_b+1$ gives

$$
G(p^{b+1})-G(p^b)=\frac{1-\delta S_b}{(p^{1+t})^{b+1}}. \tag{1}
$$

Now $G(p)\le G(n)<1$ implies $\delta>1$. By (1) the score decreases
strictly with the exponent. This forces $a=1$. But $n>m\ge3$, and for
every prime $p>3$ we have $G(p)=(1+1/p)p^{-t} < (1+1/3)3^{-t}=G(3)$.
This is the last contradiction.

We conclude $G(n)\ge1$. Since $G(m)=G(n)$, **both** endpoints dominate
1, even if $m=3$. No comparison against an even integer has been used.

## 3. The allowed exponents of each odd prime

Fix an odd prime $p$ and either endpoint $x$. Write $x=p^a u$ with
$p\nmid u$. For every $b\ge0$ the replacement $p^b u$ is odd and
positive. It may be 1, now allowed by Step 2. Cancelling $G(u)>0$
from the coprime products shows $G(p^b)\le G(p^a)$.

Use the [prime-power classification](lean/CAFormula.lean) of Sky, ported
by @senamakel and selected by @kimihiro64. Since $S_b$ increases strictly
to infinity, there is a first $A\ge0$ with $\delta S_A\ge1$.
By (1), scores increase strictly up to $A$, and decrease strictly after
$A+1$. The step from $A$ to $A+1$ is nonincreasing. The only possible
maximizing exponent is $A$, with the additional choice $A+1$ exactly
when $\delta S_A=1$.

## 4. Only one prime can tie

At a tie,

$$
p^{1+t}=p+\frac1{S_A},\qquad
p^t=1+\frac1{pS_A}\in\mathbb Q.
$$

Also $p^{1+t}\le p+1<p^2$, so $0<t<1$. If a distinct prime $q$ tied,
both $p^t$ and $q^t$ would be rational. The
[proved Alaoglu–Erdős rational prime-powers theorem](../alaoglu-erdos/PROOF.md)
would give $t\in\mathbb Z$, which is impossible. This is where the
four-exponentials result enters. Six exponentials alone would leave the
two-prime case.

## 5. Recover the integers

There is a prime $p$ with $v_p(n)>v_p(m)$, since otherwise $n\mid m$.
It is odd because it divides $n$. Step 3 forces a tie there and
$v_p(n)=v_p(m)+1$. Every other odd prime has a unique optimal exponent
by Step 4. The exponent of 2 is zero at both endpoints. Unique
factorization gives $n=pm$, as claimed.

The [Lean root](lean/OddCA.lean) implements this last argument directly.
It needs neither a global existence theorem for every parameter nor a
transfer of adjacency from the unrestricted sequence.
[Sources and changes](SOURCES.md) give exact versions and credit.
