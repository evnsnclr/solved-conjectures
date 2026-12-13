# A polynomial lower bound for the span of three powerful numbers

[Erdős 364, strong variant](README.md) · [Lean theorem](../../lean/GapStrong.lean) · [Verification](../../docs/verification.md) · [Sources and credit](../../docs/sources.md)

By [Evan Sinclair Smith](https://github.com/evnsnclr) ([ORCID](https://orcid.org/0009-0007-9097-275X)) · [BibTeX](CITATION.bib)

We use a theorem of OpenAI on systems of linear forms, specialized to the rational numbers. The central issue is to handle its exceptional set uniformly in two moving gaps.

## The assertion

An integer $`x>0`$ is *powerful* if $`p\mid x`$ implies $`p^2\mid x`$ for every prime $`p`$. Thus $`1`$ is powerful. Let $`1=n_1<n_2=4<n_3=8<n_4=9<\cdots`$ be the increasing sequence.

**Theorem.** There is a real $`c>0`$ such that for **every** $`k\ge1`$,

```math
n_{k+2}-n_k>n_k^c .
```

This is the assertion on [p. 31 of Erdős (1976)](https://users.renyi.hu/~p_erdos/1976-39.pdf#page=7). We prove the equivalent assertion $`b>n^c`$ for any powerful triple $`n,n+a,n+b`$ with $`0<a<b`$. Indeed the third element is at least the second successor of the first, and one can always take successive elements. There is no restriction on the common factors, on equality of the two gaps, or on the squarefree parts.

The proof puts $`n`$ and both shifts in one fixed system of linear forms. Its exceptional polynomial can leave infinitely many points. Divisibility in the variable $`n`$ reduces the difficult points to *finitely many ratios* $`a/b`$. A second system of linear forms treats each such ratio separately.

## 1. The precise input

Use [OpenAI, `LinearForms.uniformFormsBound`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Vojta/Unbounded/LinearForms/Bounds.lean#L23-L25) at revision `0a7d702ba75db81ba09de7600adeefcd637588c1`. Here is the needed specialization of its [statement, lines 40–66](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Vojta/Unbounded/LinearForms/UniformBound.lean#L40-L66).

For a tuple $`A=(A_1,\ldots,A_f)`$ of positive integers write

```math
h(A)=\sum_v\log\|A\|_v,\qquad
  \|A\|_v=\max_i |A_i|_v,\qquad
  r(A)=\sum_{p:\ \exists i,j,\ v_p(A_i)\ne v_p(A_j)}\log p .
```

Here $`v`$ runs over the real and prime places of $`\mathbb Q`$, with $`|p|_p=p^{-1}`$. In particular $`h(A)\le\log\max_i A_i`$. The projective radical $`r(A)`$ counts each contributing prime once. We use natural logarithms.

A frame selects an ordered list of $`k`$ entries of $`A`$, written $`A_j^*`$. Fix $`k\ge2`$, $`s\ge2`$ frame index lists, a base frame $`0`$, integral invertible matrices $`M_j\in\mathrm{GL}_k(\mathbb Z)`$, and an integer $`E\ge10k`$. Then there exist a nonzero homogeneous $`P\in\mathbb Q[X_1,\ldots,X_k]`$ and a real constant $`C`$ such that, whenever

```math
M_j A_j^*=A_0^*\quad\text{for all }j,
                \qquad P(A_0^*)\ne0 ,
```

**every** choice $`j(v)`$ of a frame at each place satisfies

```math
\Lambda(A):=\sum_v\left(k\log\|A\|_v-
               \log\left|\prod_{i=1}^k (A_{j(v)}^*)_i\right|_v\right)
 \le \left(k+\frac{100 k^2 f}{E}\right)h(A)+r(A)+C .       \tag{1}
```

This specializes the field and auxiliary parameter to $`\mathbb Q`$ and $`u=1`$, absorbing the fixed field cost in $`C`$. The height factor uses the number $`f`$ of entries of $`A`$. The degree of $`P`$ is the source's [`JetCount.exceptionalDegree`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Vojta/Unbounded/LinearForms/JetCount/Degree.lean#L17-L37) at $`(k,s,E)`$. We use only finiteness of the degree. Crucially, $`P`$ and $`C`$ are chosen before $`A`$ and $`j(v)`$. The [source guide](../../docs/sources.md) identifies the definitions and the proof of this exact input.

## 2. A fixed system for varying gaps

Assume $`b\le n`$, and put $`y=n+a,\ z=n+b,\ H=\log n,\ L=\log b`$. Let $`\operatorname{rad}(m)=\prod_{p\mid m}p`$. Since $`n,y,z`$ are powerful,

```math
\operatorname{rad}(nyz)^2\le nyz.
```

For either tuple used below, all entries divide $`nyzab`$ and are at most $`z`$. Thus

```math
h(A)\le H+\log 2,\qquad
 r(A)\le\log\operatorname{rad}(nyz)+\log(ab)
            \le \tfrac32(H+\log 2)+2L.                    \tag{2}
```

This bound holds even for nonprimitive tuples.

Use $`A=(n,a,b,y,z)`$, with base $`(n,a,b)`$ and other frame $`(n,y,z)`$. The matrix taking the other frame to the base subtracts the first entry from the second and third. Both changes have determinant one. Take $`k=3,\ s=2,\ f=5,\ E=18000`$, so the height coefficient in (1) is $`3+1/4`$.

Use the base at infinity and the other frame at every prime. By the product formula,

```math
\Lambda(A)=3h(A)+\log\frac{nyz}{nab}
           \ge 3h(A)+2H-2L .
```

For $`P(n,a,b)\ne0`$, (1) and (2) therefore give
$`2H-2L\le\tfrac74(H+\log 2)+2L+C`$, or

```math
H\le16L+7\log 2+4C.                 \tag{3}
```

## 3. Every zero of the first polynomial

Clear denominators and divide $`P(X,U,V)`$ by its largest power of $`X`$. We have a homogeneous integral polynomial

```math
F(U,V)+X G(X,U,V),\qquad F\ne0.
```

All zeros with $`n>0`$ persist. At any such zero, $`n\mid F(a,b)`$. Let $`d=\deg F`$ and let $`B\ge1`$ be the sum of the absolute values of its coefficients. If $`F(a,b)\ne0`$,

```math
n\le B b^d.                    \tag{4}
```

Otherwise $`a/b`$ belongs to the finite set of rational roots in $`(0,1)`$ of $`F(T,1)`$. Homogeneity ensures that this univariate polynomial is nonzero, also when $`F`$ is constant. Write a remaining ratio in lowest terms as $`r/m`$ with $`0<r<m`$. Then $`a=rt,\ b=mt`$ for a positive integer $`t`$.

## 4. The fixed ratios

Fix $`r,m`$ as above. Apply (1) to $`A=(n,t,y,z)`$ with the three frames

```math
(n+jt,t),\qquad j=0,r,m .
```

The first is the base. Each change to the base subtracts $`j`$ times the second coordinate from the first. Since $`t\mid a`$, (2) applies. Set $`k=2,\ s=3,\ f=4,\ E=6400`$. This time the height coefficient is $`2+1/4`$. Write the new polynomial and constant as $`Q_{r,m}`$ and $`C_{r,m}`$.

Choose the base at infinity. For a prime $`p`$ choose a first entry $`w\in\{n,y,z\}`$ minimizing $`|w|_p`$. Write the other two entries of that set as $`u,v`$. With $`\Delta=ab(b-a)>0`$,

```math
|\Delta|_p=|w-u|_p|w-v|_p|u-v|_p\le |u|_p |v|_p.
```

Indeed the first two factors have the indicated bounds by ultrametricity, and the third is at most one. Hence $`|tw|_p|\Delta|_p\le|tnyz|_p`$. Sum the negative logarithms of the finite-place products and subtract $`\log(nt)`$ at infinity. The product formula gives

```math
\Lambda(A)\ge2h(A)+\log\frac{tnyz}{\Delta nt}
            \ge2h(A)+2H-3L .
```

Consequently, for $`Q_{r,m}(n,t)\ne0`$,

```math
H\le20L+7\log 2+4C_{r,m}.           \tag{5}
```

If $`Q_{r,m}(n,t)=0`$, homogeneity and $`t>0`$ imply that $`n/t`$ lies in the finite root set of $`Q_{r,m}(T,1)\ne0`$. Thus for some $`B_{r,m}\ge1`$,

```math
n\le B_{r,m}t\le B_{r,m}b.      \tag{6}
```

Empty root sets are harmless. This treats even a line on which the first polynomial vanishes identically.

## 5. One exponent and no exceptions

Only finitely many ratios occur in (5) and (6). Equations (3)–(6) give inequalities $`H\le A L+B'`$ from a fixed finite list. Because $`L\ge\log2`$, replacing each $`A`$ by $`A+|B'|/\log2`$ and taking the maximum with $`1`$ yields a single $`K\ge1`$ such that $`\log n\le K\log b`$. This also holds for $`b>n`$. Set

```math
c=\frac{1}{K+1}>0 .
```

Then $`c\log n<\log b`$ since $`\log b>0`$. This proves the strict inequality for every triple, including $`n=1`$. $`\square`$

The proof gives existence without a numerical value for the all-index exponent. A hypothetical powerful triple $`n,n+1,n+2`$ would have $`n<2^{1/c}`$. The question of excluding every such triple remains separate.

## 6. Correspondence to the formal statement

The [Formal Conjectures declaration](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/364.lean#L45) uses `Nat.nth` with indices starting at zero. The definition makes zero powerful because its finite prime-factor set is empty. This prepends zero to the sequence above. Its inequality holds since $`0^c=0`$ for $`c>0`$. All positive indices agree with the enumeration in the positive sequence. The displayed subtraction elaborates as subtraction of *real casts*. Strict monotonicity makes this equal to the cast of natural subtraction.

[GapBase](../../lean/GapBase.lean) gives the definitions. [GapMean](../../lean/GapMean.lean) handles the product formula and height. [GapRad](../../lean/GapRad.lean) bounds the radical. [GapGenericData](../../lean/GapGenericData.lean) and [GapGeneric](../../lean/GapGeneric.lean) implement §2. [GapPolynomial](../../lean/GapPolynomial.lean) and [GapSlope](../../lean/GapSlope.lean) handle the exceptional equations. [GapFixed](../../lean/GapFixed.lean) implements §4. [GapCases](../../lean/GapCases.lean), [GapFinish](../../lean/GapFinish.lean) and [GapApplication](../../lean/GapApplication.lean) combine the estimates. [GapStrong](../../lean/GapStrong.lean) supplies the deep theorem by name. The [verification record](REVIEW.md) distinguishes elaboration, axiom inventories and proof replay.
