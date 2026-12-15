# The Erdős–Ulam rational distance problem

[Four-page PDF](proof/Proof.pdf) · [TeX](proof/Proof.tex) · [Lean](lean/Ulam.lean) · [Verification](VERIFY.md) · [Sources](SOURCES.md)

**Theorem.** If every pair of points of $U\subseteq\mathbb{R}^2$ is at rational Euclidean distance, then $U$ is not dense in $\mathbb{R}^2$.

The distinction between distances and squared distances is decisive. The dense set $\mathbb{Q}^2$ has rational squared distances. For the problem here, each squared distance is the *square of a rational*. We use the resulting parity constraint at prime ideals.

The proof specializes the argument of [Hector Pasten, Theorems 7.1 and 8.1](https://people.math.harvard.edu/~hpasten/preprints/DefUlam.pdf) to points paired with their complex conjugates. We supply the number-field input from OpenAI's [formal linear forms theorem](../../lean/OAI/NumberTheory/Vojta/Unbounded/LinearForms/Bounds.lean). The corresponding Lean proof derives the needed three-term inequality without an additional $abc$ hypothesis.

**Earlier proofs.** [Max Guillabert (CRX)](https://github.com/max-otc/crx-erdos-212/blob/40dddfdda7c8c79aacaaa7ab5bf20b5e92568da3/Solution.lean#L17-L19) used five marked points and a joint radical bound. [An Xiru](https://github.com/dawncx0825/jsp-000196-erdos-212-lean/blob/fb16a5ccc159faad1444191414e7dc13c8e8871a/JSP196/Main.lean#L13-L19) formalized [Peilin Liu’s six-point argument](https://github.com/peilinliu66-dev/number-theory-notes/blob/9a5d202c80bca172d41f5913a1bfb2f5827eee87/JSP-000196.md#L14-L48) using strong Bombieri–Lang. Both Lean proofs address the equivalent complex-plane formulation of Erdős #212. Here we use 47 marked points and a three-term height inequality.

## Putting all points in one field

Suppose that $U$ is dense. Identify the plane isometrically with $\mathbb{C}$. For distinct $p,q\in U$, send $z$ to $(z-p)/(q-p)$. This is a homeomorphism and it scales distances by $1/|q-p|\in\mathbb{Q}$. The image $S$ is dense, contains $0,1$ and still has rational distances.

For every $z\in S$ we have

$$
z\overline{z}=|z|^2\in\mathbb{Q},\qquad z+\overline{z}=|z|^2+1-|z-1|^2\in\mathbb{Q}.
$$

Density supplies a nonreal $w\in S$. It is a root of a monic quadratic over $\mathbb{Q}$ by the preceding identities, so $L=\mathbb{Q}(w)$ is imaginary quadratic and contains $\overline{w}$. For any $z\in S$, polarization gives

$$
z\overline{w}+\overline{z} w=|z|^2+|w|^2-|z-w|^2\in\mathbb{Q}.
$$

Together with $z+\overline{z}\in\mathbb{Q}$ this is a linear system over $L$ with determinant $w-\overline{w}\ne0$. Thus $z,\overline{z}\in L$ for *every* $z\in S$. This is a complex-coordinate version of the normalization attributed to Kemnitz in [Solymosi and de Zeeuw, Lemma 3.4](https://arxiv.org/pdf/0806.3095v2).

Fix 47 distinct points $a_1,\ldots,a_{47}\in S$ and put $b_j=\overline{a_j}$. For $x\in S$ write $y=\overline{x}$. The distance hypothesis now gives

$$
(x-a_j)(y-b_j)=|x-a_j|^2\in\{r^2:r\in\mathbb{Q}\} \qquad(1\leq j\leq47). \tag{1}
$$

We will show that all but finitely many pairs $(x,y)$ satisfy one fixed nonzero polynomial equation. That is incompatible with density.

## The arithmetic input

Write $d=[L:\mathbb{Q}]$. For a prime ideal $\mathfrak{p}$ of $L$ let $\mathrm{N}\mathfrak{p}$ be its absolute norm, and normalize $\operatorname{ord}_{\mathfrak{p}}$ to have value group $\mathbb Z$. For a nonzero tuple $A=(A_i)$ use the absolute logarithmic projective height

$$
h([A])=\frac{1}{d}\left( \sum_{\sigma:L\hookrightarrow\mathbb{C}}\log\max_i|\sigma A_i| -\sum_{\mathfrak{p}}\min_i\operatorname{ord}_{\mathfrak{p}}(A_i)\log\mathrm{N}\mathfrak{p}\right),
$$

where $\operatorname{ord}_{\mathfrak{p}}(0)=+\infty$. Set $h(x)=h([x:1])$. The product formula gives $h(1/x)=h(x)$ for $x\ne0$, and conjugation gives $h(y)=h(x)$. For a tuple with no zero entry set

$$
\operatorname{rad}[A]=\frac1d\sum_{\substack{\mathfrak{p}:\ \text{the orders of the }A_i\\
\text{are not all equal}}}\log\mathrm{N}\mathfrak{p} .
$$

In particular each contributing prime ideal appears once.

**Three-term inequality.** For any $\delta>0$ there is a constant $B=B(L,\delta)$ such that every $t\in L\setminus\{0,1\}$ satisfies

$$
h(t)\le h([t:1-t:-1])\le(1+\delta)\operatorname{rad}[t:1-t:-1]+B . \tag{2}
$$

The first inequality follows place by place from the entry $-1$. For the second, the three entries are nonzero and sum to zero. Apply OpenAI's [three-term deduction](lean/extra/OAI/NumberTheory/Vojta/Unbounded/HigherAbc/ThreeTerms.lean) from the [exceptional-degree bound](lean/extra/OAI/NumberTheory/Vojta/Unbounded/HigherAbc/DegreeEstimate.lean) at $n=2$, with the latter supplied by [`uniformFormsBound`](../../lean/OAI/NumberTheory/Vojta/Unbounded/LinearForms/Bounds.lean). Take $c=1+\delta$ and $u=1$ in [`AbsoluteTriple`](lean/extra/OAI/NumberTheory/Vojta/Unbounded/HigherAbc/ExceptionalDegree.lean). The field cost is constant since $L$ is fixed. There is no remaining exceptional polynomial in this specialization.

## Two auxiliary polynomials

The space of polynomials in $L[X,Y]$ of degree at most six in each variable has dimension $7^2=49$. The 47 equations $Q(a_j,b_j)=0$ are linear in the coefficients. Choose a nonzero solution $Q$.

Next put $A(X)=\prod_{j=1}^{47}(X-a_j)$. The polynomial Belyi construction, used here as in the approach Pasten credits to Elkies, gives $R,E\in\mathbb{Q}[X]$ and $H\in L[X]$ such that, for $D=\deg R>0$,

$$
\begin{gathered}
R(R-1)=R'E,\qquad R(R-1)\mid E^{2D},\\
E=AH,\qquad \deg H=D-46.
\end{gathered} \tag{3}
$$

Indeed, apply [`exists_belyi`, lines 268–273](lean/extra/OAI/NumberTheory/Vojta/Unbounded/BelyiPolynomial.lean#L268-L273) to the images of the $a_j$ in an algebraic closure of $\mathbb{Q}$. It gives the two relations on the first line and $\deg E=D+1$ with all the prescribed zeros. Injectivity brings these zeros back to $L$. Distinctness gives $A\mid E$, hence the second line and $D\ge46$.

## Counting each prime once

Let $x\in S$, $y=\overline{x}$ and $t=R(x)$. Omit the finitely many $x$ with $t=0$ or $1$. The first identity in (3) then gives $E(x)\ne0$, so $H(x)\ne0$ and $x\ne a_j$ for every $j$. We restrict attention to $Q(x,y)\ne0$.

For $u\in L^\times$ let

$$
Z(u)=\frac1d\sum_{\mathfrak{p}}\max(\operatorname{ord}_{\mathfrak{p}}u,0)\log\mathrm{N}\mathfrak{p}, \qquad P(u)=Z(1/u).
$$

Put $P(0)=0$. The finite-place contribution to $h(u)$ is $P(u)$. Consequently $P(u)\le h(u)$ and $Z(u)\le h(1/u)=h(u)$ for nonzero $u$.

Exclude the finitely many primes where any $a_j$ or $b_j$ is nonintegral, or any coefficient of $Q,R,E,A,H$ or $E^{2D}/(R(R-1))$ is nonintegral. These primes contribute $O(1)$ to the radical, with a bound independent of $x$. In particular the two families of marks are integral at the *same* remaining primes.

Fix any other prime $\mathfrak{p}$ counted in $\operatorname{rad}[t:1-t:-1]$. A pole of either coordinate is covered by $P(x)+P(y)$. Otherwise $x,y$ and $t$ are integral at $\mathfrak{p}$. The last entry of the triple is a unit, so either $t$ or $1-t$ vanishes modulo $\mathfrak{p}$. Since the quotient in (3) is integral there, $E(x)^{2D}$ and hence $E(x)$ vanish modulo $\mathfrak{p}$. If $H(x)$ vanishes modulo $\mathfrak{p}$, charge this prime to $Z(H(x))$.

In the remaining case choose any $j$ with $x\equiv a_j\pmod{\mathfrak{p}}$. Such a $j$ exists since $E=AH$.

* If $y\equiv b_j\pmod{\mathfrak{p}}$, then $Q(x,y)\equiv Q(a_j,b_j)=0$ modulo $\mathfrak{p}$. The term $Z(Q(x,y))$ covers the prime.

* Otherwise $y-b_j$ is a unit at $\mathfrak{p}$. By (1),

$$
\operatorname{ord}_{\mathfrak{p}}(x-a_j)=\operatorname{ord}_{\mathfrak{p}}((x-a_j)(y-b_j))\in 2\mathbb Z_{>0}.
$$

The prime is covered by $\frac12 Z(x-a_j)$. This is where we use rational distances.

The argument takes place at a single prime ideal throughout. It works even when conjugation moves that prime, or when several marks have the same reduction. Summing the individual bounds gives

$$
\begin{aligned}
\operatorname{rad}[t:1-t:-1]\ \le {}&P(x)+P(y)+Z(H(x))+Z(Q(x,y))\\
&{}+\tfrac12\sum_{j=1}^{47} Z(x-a_j)+O(1).
\end{aligned} \tag{4}
$$

The single term $Z(Q(x,y))$ covers simultaneous contacts across all 47 marks. Its contribution to the height estimate below is controlled by the two degrees of $Q$.

## Height growth and the contradiction

For fixed $F\in L[X]$ of positive degree $m$,

$$
h(F(x))=m h(x)+O(1). \tag{5}
$$

Indeed, at a place $v$ consider the ratio $\max(1,|F(x)|_v)/\max(1,|x|_v)^m$. At finite places where the coefficients are integral and the leading one a unit, this ratio is one. At each remaining place it is bounded above and bounded away from zero. For large $|x|_v$ the leading term dominates. On bounded inputs the numerator is at least one and has a fixed upper bound. Summing the weighted logarithms proves (5). The upper estimate holds for constants as well. Bounding each monomial of $Q$ locally gives

$$
h(Q(x,y))\le 6h(x)+6h(y)+O(1)=12h(x)+O(1).
$$

Here the local upper factors can be the maximum coefficient norm at finite places and the sum of the coefficient norms at infinite places, each replaced by its maximum with one.

Apply these bounds to (4). Since $h(y)=h(x)$, we obtain

$$
\operatorname{rad}[t:1-t:-1] \le\left(2+(D-46)+12+\frac{47}{2}\right)h(x)+O(1) =\left(D-\frac{17}{2}\right)h(x)+O(1).
$$

On the other hand $h(t)\ge D h(x)-O(1)$ by (5). Taking $\delta=1/D$ in (2) and rearranging yields

$$
\left[D-\left(1+\frac1D\right)\left(D-\frac{17}{2}\right)\right]h(x) =\left(\frac{15}{2}+\frac{17}{2D}\right)h(x)\le O(1).
$$

The coefficient is positive and all constants are fixed. Thus $h(x)$ is bounded. Northcott's theorem gives only finitely many such $x$ in $L$.

Here finiteness can also be seen directly. Bounded height bounds $|x|$ and the norm $m$ of the denominator ideal $\{a\in\mathcal O_L:ax\in \mathcal O_L\}$. This ideal contains $m$ since its additive index is $m$. Hence $mx$ is integral. Its trace and norm are bounded integers because the other embedding sends $mx$ to its complex conjugate. There are only finitely many resulting quadratic equations and finitely many possible $m$.

Together with the two omitted fibers, this shows that $Q(z,\overline{z})=0$ on $S$ outside a finite set. Removing finitely many points preserves density in $\mathbb{C}$, so continuity gives this equality everywhere. The polynomial $Q(U+iV,U-iV)$ vanishes for all real $U,V$. Applying the univariate root bound in each variable makes it the zero polynomial over $\mathbb{C}$. The substitution has determinant $-2i\ne0$, contradicting $Q\ne0$.

## Where to find each step in Lean

| Step | Source |
| --- | --- |
| Common field and plane geometry | [Normalization and the two linear equations](lean/Ulam.lean#L203-L312) |
| Three-term inequality | [Absolute triples and specialization](lean/Ulam.lean#L31-L49) |
| Auxiliary polynomials | [Factorization](lean/Ulam.lean#L53-L83) and [interpolation](lean/Ulam.lean#L539-L587) |
| Prime counts | [Good primes](lean/Ulam.lean#L665-L735), [squares](lean/Ulam.lean#L775-L801) and [sum over places](lean/Ulam.lean#L851-L917) |
| Height bounds | [Polynomial estimates](lean/Ulam.lean#L393-L519) and [Northcott](lean/Ulam.lean#L937-L1016) |
| Conclusion | [Polynomial identity](lean/Ulam.lean#L126-L185), [density](lean/Ulam.lean#L319-L375) and [final theorems](lean/Ulam.lean#L1033-L1071) |
