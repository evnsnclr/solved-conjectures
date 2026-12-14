# A uniform square test for integral translates

For integers $x,a$ write $f(T)=(T+x)^2+a$. Let $B_n$ consist of pairs
$(x,a)$ with $a\ne0$ and $f(i)$ an integer square for $0\le i<n$.
We prove that $B_M$ is empty for some positive $M$. All roots of squares
may be chosen independently, including zero. The proof never requires
positive $x$, any particular sign of $a$, or monotonicity of the squares.

The key step is to put **all** 27-term examples on a single algebraic
curve in the coefficient plane. Such a curve can contain infinitely
many integer points. Translation lets us use a longer block first.
This is the route [checked in Lean](lean/BuchiRoot.lean).
The [separate argument for finiteness at 27](PASTEN.md) is unnecessary
for this proof.

## 1. What finiteness buys

Suppose $N\ge1$ and $|B_N|=K<\infty$. Every member of $B_{N+K}$
would supply the $K+1$ distinct members $(x+j,a)$ of $B_N$ for
$0\le j\le K$, since $j+(N-1)\le K+N-1$. This is impossible.
In particular, finiteness of $B_{27}$ would give $M=27+|B_{27}|$.
The same argument will be used at a length $N$ determined later.
See [BuchiFinish](lean/BuchiFinish.lean).

## 2. A fixed system of linear forms

Put $b=2x$, $c=x^2+a$ and $L_i=c+ib+i^2$ for $i=0,\ldots,26$.
Initially assume that all entries of the integral vector

$$
A=(1,b,L_0,\ldots,L_{26})
$$

are nonzero. At a place $v$ of $\mathbb Q$ use the usual absolute value
or $|p|_p=1/p$. Write $H=\sum_v\log\|A\|_v$, with the maximum norm.
Write $\lambda_v(u)=\log\|A\|_v-\log|u|_v$ for an entry of $A$.
Each loss is nonnegative and for **each fixed entry** the sum over
places equals $H$ by the product formula. At finite places the norm is
one, so $H=\log\|A\|_\infty$. The local radical $R_v$ is zero at
infinity and otherwise is $\log p$ if some entry is a nonunit at $p$,
zero if all are units.

Use the 27 frames $(1,b,L_i)$, with reference $(1,b,c)$. Subtracting
$i^2$ times the first entry and $i$ times the second from the third
takes each frame to the reference by a unimodular integral matrix.
See [BuchiForms](lean/BuchiForms.lean).

The deep input is OpenAI's
[uniform linear forms theorem](../../lean/OAI/NumberTheory/Vojta/Unbounded/LinearForms/Bounds.lean#L23-L25)
with the [specified quantifiers](../../lean/OAI/NumberTheory/Vojta/Unbounded/LinearForms/UniformBound.lean).
The frame size is 3, the number of coordinates 29, and $E=26100\ge30$,
so the height multiplier is $3+100\cdot 3^2\cdot29/26100=4$.
There is a nonzero rational homogeneous polynomial $P$ in three variables.
Fix the rate parameter $u=1$ and the field $\mathbb Q$. There is then a
constant $C_0$, including the fixed field cost, such that whenever
$P(1,b,c)\ne0$, every choice $v\mapsto i(v)$ satisfies

$$
\sum_v S_v\le4H+\sum_v R_v+C_0,\qquad
S_v=\lambda_v(1)+\lambda_v(b)+\lambda_v(L_{i(v)}).
$$

Both $P$ and $C_0$ are fixed before choosing the point or the local frames.
The possibly enormous degree is immaterial. No varying field or conjectural
discriminant estimate enters this application.

## 3. Two local estimates

Choose $i(v)$ maximizing $\lambda_v(L_i)$ and call that maximum $m_v$.

**Interpolation.** There is a fixed nonnegative function $e_v$ of finite
support such that at most two of the marked losses exceed $e_v$. For
three distinct marks $i,j,k$, the coefficient of $L_i$ in the formula
for $U+Vb+Wc$ is

$$
\frac{U-(j+k)V+jkW}{(i-j)(i-k)}.
$$

Use cyclic permutations for the other two. This is Lagrange interpolation
of $T^2+bT+c$. It recovers each entry of $A$, using $(U,V,W)$ equal to
$(1,0,0)$, $(0,1,0)$ or $(r^2,r,1)$. The coefficients, over all triples
and entries, are a fixed finite list. Take $e_v$ to bound the logarithms
of their nonzero absolute values and zero, adding $\log 3$ at infinity.
Outside finitely many primes one may take zero. The triangle inequality
at infinity and its ultrametric version elsewhere give

$$
\|A\|_v\le \exp(e_v)\max(|L_i|_v,|L_j|_v,|L_k|_v).
$$

Thus every triple contains a loss at most $e_v$. In particular
$\sum_i\lambda_v(L_i)\le 2m_v+27e_v$. In
[BuchiLoss](lean/BuchiLoss.lean) the factor 27 is included in the final error.

**Truncation.** At a finite place with nonzero radical, either $b$ is a
nonunit, so $\lambda_v(b)\ge\log p$, or an $L_i$ is a nonunit.
In the latter case $L_i$ is a nonzero square and $m_v\ge2\log p$.
Consequently $2R_v\le2\lambda_v(b)+m_v$, also true at infinity.
This accounts for the extra coordinate $b$ as well as primes dividing
several values. See [BuchiRadical](lean/BuchiRadical.lean).

Combining the estimates and dropping $4\lambda_v(1)\ge0$ gives

$$
\sum_i \lambda_v(L_i)+4R_v\le4S_v+27e_v.
$$

Sum over places and use the arithmetic input. The radicals cancel, leaving

$$
27H\le16H+4C_0+27\sum_v e_v.
$$

Hence $11H$ is bounded by a fixed constant. In particular $|b|$ is
bounded off the exceptional equation. See [BuchiHeight](lean/BuchiHeight.lean).

## 4. Keep every exceptional case

Choose a nonnegative bound $B$ for $|b|$ in the preceding step and form

$$
Q(X_0,X_1,X_2)=P(X_0,X_1,X_2)
\prod_{t\in\mathbb Z,\ |t|\le B}(X_1-tX_0)
\prod_{i=0}^{26}(X_2+iX_1+i^2X_0).
$$

Each factor is a nonzero homogeneous polynomial, hence so is $Q$.
The first product includes $b=0$ and the second covers zero evaluations.
Every $(x,a)\in B_{27}$ satisfies $Q(1,2x,x^2+a)=0$. This is
[the equation proved in Lean](lean/BuchiEquation.lean).

## 5. Eliminate the exceptional curves by translation

Let $d$ be the degree of $Q$ and set $N=2d+27$. For any $(x,a)\in B_N$,
the polynomial $q_a(T)=Q(1,2T,T^2+a)$ of degree at most $2d$ has
$2d+1$ distinct roots $x,x+1,\ldots,x+2d$. It therefore vanishes
identically. We must still control those $a$ for which this can happen.

There is a rational vector $v$ with $v_0 Q(v)\ne0$, since the product
is nonzero and $\mathbb Q$ is infinite. By homogeneity normalize $v_0=1$.
With $t=v_1/2$, the polynomial $U(Z)=Q(1,2t,t^2+Z)$ is nonzero
at $v_2-t^2$. Every surviving $a$ is a root of this **one** polynomial,
so there are finitely many possibilities. For each, $y^2=x^2+a$ at
index zero gives $(y-x)(y+x)=a\ne0$. Both factors have absolute
value at most $|a|$, whence $|x|\le|a|$.

Thus $B_N$ is finite by [BuchiEscape](lean/BuchiEscape.lean). Step 1
now proves the [exact existential](lean/BuchiRoot.lean) with
$M=N+|B_N|$. The argument provides no evaluated numerical length.
