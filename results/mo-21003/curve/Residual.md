# A genus-one residual point by linear algebra

This is the argument implemented in [Residual.lean](Residual.lean)
for the part of genus one left by [RRSmall.lean](RRSmall.lean).
Its conclusion is a nonidentity $k$-embedding $K\to K$, with $k=\mathbb Q(f)$ and
$K=\mathbb Q(X,Y)$. It gives [`AlternatePoint f`](../Obstruction.lean)
by applying the embedding to $X,Y$. The proof uses Riemann–Roch only over
$k$. It does not require a rational place or a group law on a curve.

## The filtration

More generally let $K/k$ be a finitely generated extension of transcendence
degree one in characteristic zero, with $k$ relatively algebraically closed
in $K$. Assume genus one in the function-field sense. Fix a transcendental
$x\in K$ and put $D=(x)_\infty$, $d=\deg D$ with residue degrees included.
If $[K:k(x)]\le2$, the [projection obstruction](../Quadratic.lean)
already applies to the pencil. Otherwise $d\ge [K:k(x)]\ge3$ by
[Li's polar bound][polar]. To obtain the embedding even in the small-degree
case one may replace $x$ by $x^3$ within the same chart. This triples
the positive polar degree. Henceforth $d\ge3$. For $n\ge0$ put
$V_n=L(nD)$ and $R=\bigcup_{n\ge0}V_n$. The divisor inequalities give
$V_m V_n\subset V_{m+n}$. We have $V_0=k$ and
$\dim_k V_n=nd$ for $n\ge1$ by [Riemann–Roch][rr].
Also $\operatorname{Frac}R=K$. For $0\ne y\in K$ put $E=(y)_\infty$.
For $nd>\deg E$ take $0\ne w\in L(nD-E)$ by the same formula.
Then $w,wy\in V_n$.

## One equation of exact order $d-1$

Extend $d/dx$ to a $k$-derivation $\partial$ of $K$ using separability of
$K/k(x)$. Its kernel is $k$. Indeed if $\partial y=0$ for $y$ transcendental
over $k$, then $K/k(y)$ is finite separable, so $\partial$ vanishes on all
of $K$, contradicting $\partial x=1$.

For any $m$ independent elements $y_i$ over $k$, the matrix
$(\partial^j y_i)_{0\le j<m,\,1\le i\le m}$ is invertible over $K$.
Induct on $m$, the singleton case being immediate. Normalize a nonzero
kernel vector to have last coordinate one, after permuting columns.
Differentiate the first $m-1$ row equations and subtract the next ones.
By induction on the first $m-1$ elements, every coefficient has derivative
zero. The zeroth row then contradicts independence over $k$.

Choose a basis $z_1=1,z_2=x,\ldots,z_d$ of $V_1$. Solve for $a_i\in K$ by

$$
 \sum_i a_i\partial^j z_i=
 \begin{cases}
 0 & 0\le j<d-1,\\
 (d-1)! & j=d-1 .
 \end{cases}
$$

The $a_i$ are independent over $k$. Otherwise, after relabelling, write
$a_d=\sum_{i<d}b_i a_i$ with $b_i\in k$. The first $d-1$ rows then
annihilate $(a_i)_{i<d}$ in the Wronskian of the independent elements
$z_i+b_i z_d$ for $i<d$. Invertibility would force all $a_i=0$.

Set $B=K\otimes_k R$ as a left $K$-algebra,
$B_n=K\otimes_k V_n\subseteq B$ and $F=\sum_i a_i\otimes z_i$.
For $s\ge1$ define the $K$-algebra map

$$
 J_s:B\longrightarrow K[T]/(T^s),\qquad
 1\otimes z\longmapsto \sum_{0\le j<s}\frac{\partial^j z}{j!}T^j.
$$

This is multiplicative by the iterated product rule. The coefficients lie
in $K$, so no stability of $R$ under $\partial$ is needed. For
$t=1\otimes x-x\otimes1$ one has $J_s(t)=T$, proving surjectivity.
Crucially $J_{d-1}(F)=0$ and $J_d(F)=T^{d-1}$.

## The quotient has dimension exactly $d$

Let $G_n=V_n/V_{n-1}$ with $V_{-1}=0$. Write $X_n:G_n\to G_{n+1}$
for multiplication by $x$ and $Z_{i,n}$ for multiplication by $z_i$.
Each $X_n$ is injective. For $n\ge1$, if $y\in V_n$ and $xy\in V_n$,
then at each pole $v$ of $x$ we have
$v(y)\ge -(n-1)D(v)$, while away from the poles $y$ was already regular.
For $n=0$ use $x\notin k$. Since $\dim G_n=d$ for $n\ge2$, the maps
$X_n$ are isomorphisms from that stage onward.

Fix $n\ge2$. On $G_n$ let $T_i=X_n^{-1}Z_{i,n}$. These operators commute,
since

$$
 X_{n+1}X_n T_iT_j=Z_{i,n+1}Z_{j,n}
                  =Z_{j,n+1}Z_{i,n}=X_{n+1}X_n T_jT_i.
$$

In particular $T_2=1$. Let $C=k[T_1,\dots,T_d]\subseteq\operatorname{End}_k G_n$,
a finite-dimensional commutative algebra. Then $\sum_i a_i\otimes T_i$
is a unit in $K\otimes_k C$. Indeed, if a maximal ideal contained it,
the image $E$ of $C$ in the residue field would be a finite-dimensional
domain over $k$, hence a field. The induced map from $K\otimes_k E$ to
the residue field is injective because its source is a field by
[relative algebraic closure in characteristic zero][tensor].
But $\sum_i a_i\otimes \overline T_i\ne0$ there by independence of the
$a_i$ over $k$ and $\overline T_2=1$. This contradiction proves the unit
claim. Only a finite extension of scalars in linear algebra is used here.

On $K\otimes_k G_n$, the unit acts as the operator obtained by multiplying
by $F$ on the graded pieces and then applying $1\otimes X_n^{-1}$.
Consequently multiplication by $F$ induces an isomorphism
$K\otimes_k G_n\to K\otimes_k G_{n+1}$ for $n\ge2$. It is injective for
$n=0,1$ as well, since it commutes with multiplication by $1\otimes x$
and one can shift to degree two by the injective $X_j$. Tensoring vector
spaces preserves the filtration quotients. Thus every nonzero $b\in B$ of
least filtration degree $n$ has $Fb$ of least degree $n+1$. In particular
multiplication by $F$ is injective and $(F)\cap B_n=F B_{n-1}$ for $n\ge1$.
For $n\ge2$ the image of $B_n$ in $A=B/(F)$ therefore has dimension
$nd-(n-1)d=d$. These nested images exhaust $A$, proving $\dim_K A=d$.

## The residual character

The induced surjection $A\to K[T]/(T^{d-1})$ has one-dimensional kernel
$I$. Multiplication on this ideal gives a unital $K$-algebra character
$\varphi:A\to\operatorname{End}_K(I)=K$. Write $\epsilon:A\to K$ for the
diagonal map induced by $J_1$, and continue to denote the class of $t$ by $t$.

Suppose $\varphi=\epsilon$. Then $I^2=tI=0$ because both $I$ and $t$
are killed by $\epsilon$. Since $t^{d-1}\in I$, we get $t^d=0$.
Compare the natural map $\psi:R\to A$ with the map $\chi:R\to A$ given
by $J_d$ on $1\otimes R$ followed by $T\mapsto t$. They agree modulo $I$,
and both send $x$ to $x+t$. Their difference $\Delta$ takes values in $I$
and obeys $\Delta(yz)=y\Delta(z)+z\Delta(y)$, since the action on $I$
is diagonal. For any $z\in R$ clear denominators in its separable minimal
polynomial over $k(x)$ to get $P(x,z)=0$ with $P\in k[U,V]$ and
$P_V(x,z)\ne0$. Applying $\Delta$ gives $P_V(x,z)\Delta(z)=0$.
Hence $\psi=\chi$. Now $F=0$ in $A$ implies $t^{d-1}=0$ by $J_d(F)$.
Moreover $A$ is generated over $K$ by $\psi(R)\subseteq K[t]$.
Thus $\dim_K A\le d-1$, a contradiction. This last dimension check is
essential because $t^{d-1}\in I$ alone does not imply $t^{d-1}\ne0$.

Finally let $\theta=\varphi\psi:R\to K$. If $0\ne h\in\ker\theta$,
then every $z\in R$ transcendental over $k$ gives a relation
$\sum_i p_i(z)h^i=0$ with $p_i\in k[U]$ and $p_0\ne0$. Use the minimal
polynomial of $h$ over $k(z)$ and clear denominators. Consequently
$p_0(\theta z)=0$. Full constants then gives $\theta(R)\subseteq k$,
including the elements already algebraic over $k$. This contradicts
$\sum_i a_i\theta(z_i)=0$ and $\theta(1)=1$. Hence $\theta$ extends
to a $k$-embedding of $K=\operatorname{Frac}R$ into $K$. It differs from
the identity since $A$ is generated by $\psi(R)$ and $\varphi\ne\epsilon$.

## Formal implementation

[Guanghao Li's formalization][li] supplies the chart divisor theory,
`exists_isCanonical`, `ell_eq_of_deg_ge`, `ell_zero`,
`finiteDimensional_RRspace_aux` and `finrankAdjoin_le_deg_polar`.
The
[separating chart](Chart.lean) provides the compatible fields. The port
imports Li's main theorem directly and derives the genus-one dimension
formula locally. OpenAI's [field derivation API][deriv] supplies
`derivation_of_independent` and `deriv_zero_of_isAlgebraic_adjoin`.

* [JetData](JetData.lean) and [Wronskian](Wronskian.lean) construct the
  derivation, choose a basis containing 1 and x and solve the linear system.
* [Filtration](Filtration.lean) and [GradedUnit](GradedUnit.lean) give
  the fraction field and the associated graded calculation.
  [FilteredDimension](FilteredDimension.lean) and [SectionRank](SectionRank.lean)
  give the quotient dimension. The independent coefficients and a linear
  functional on the right factor prove nonvanishing of the equation.
* [Taylor](Taylor.lean) constructs the jet maps. [Character](Character.lean)
  obtains the residual character on a one-dimensional ideal.
  [Delta](Delta.lean) and [Diagonal](Diagonal.lean) rule out the diagonal.
* [ResidualLift](ResidualLift.lean) extends the character to K and extracts
  the second point. Injectivity uses divisibility of a nonzero element of
  $k[z]$ by a given nonzero element algebraic over $k[z]$.
* [Residual](Residual.lean) proves the no-degree-two case.
  [HighGenus](HighGenus.lean) combines the two arguments.

[li]: https://github.com/vaca22/riemann-roch-function-fields/tree/dbca5beed1da77e2ecd1eec207d0451fa57e8aa6
[polar]: https://github.com/vaca22/riemann-roch-function-fields/blob/dbca5beed1da77e2ecd1eec207d0451fa57e8aa6/RiemannRoch/Genus/Polar.lean#L659-L675
[rr]: https://github.com/vaca22/riemann-roch-function-fields/blob/dbca5beed1da77e2ecd1eec207d0451fa57e8aa6/RiemannRoch/RiemannRochTheorem/Corollaries.lean#L43-L59
[tensor]: ../GeometricField.lean#L245-L252
[deriv]: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Shared/FieldDerivation.lean#L153-L205
