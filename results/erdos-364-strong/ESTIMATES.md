# How large can the exponent be?

[Statement](README.md) · [Proof](PROOF.md) · [Verification](REVIEW.md)

The exponent in the theorem must work even for isolated examples. One [triple recorded on Left to Solve](../../docs/sources.md#earlier-bounds-and-contributions) is particularly restrictive.

```math
\begin{aligned}
105879134691 &= 8919^2\cdot 11^3,\\
105879134792 &= 115043^2\cdot 2^3,\\
105879134933 &= 143^2\cdot 173^3.
\end{aligned}
```

Each number is powerful and the span is 242. Thus every candidate exponent valid for all triples satisfies

```math
c < \frac{\log 242}{\log 105879134691}<\frac{13}{60}.
```

[GapWitness.lean](../../lean/GapWitness.lean) verifies the factorizations and the bound. A single example places no restriction on a statement about sufficiently large integers.

## An exponent for sufficiently large integers

The proof gives more information if we allow an unknown threshold. Put $`D=\operatorname{exceptionalDegree}(3,2,18000)`$ using the [upstream definition](../../lean/OAI/NumberTheory/Vojta/Unbounded/LinearForms/JetCount/Degree.lean#L17-L37). Write $`M=\max(20,D)`$. For a powerful triple $`n,n+a,n+b`$, write $`H=\log n`$ and $`L=\log b`$.

The four bounds (3)–(6) in the [proof](PROOF.md) have slopes $`16,d,20,1`$ with $`d\le D`$. Taking the largest additive constant gives $`H\le ML+B`$. If $`H\ge(M+1)L`$, then $`L\le B`$ and $`H\le(M+1)B`$. Hence $`b>n^{1/(M+1)}`$ for sufficiently large $`n`$. The unknown constant $`B`$ determines the threshold. See [GapDegreeClosed.lean](../../lean/GapDegreeClosed.lean).

## A second proof using a moving quartic

Allow arbitrary positive integers $`n,a,b`$ with $`a<b`$. Set

```math
F(X,Y)=XY(X+aY)(X+bY),\quad W=F(n,1),\quad
h(F)=\log\max(1,a+b,ab).
```

Write $`R=\log\operatorname{rad}(W)`$, counting each prime once. For every $`\eta>0`$ there is a constant $`C_\eta\ge0`$, independent of all three integers, such that

```math
(2-\eta)H\le R+C_\eta(1+h(F)).
```

Here is how to get the uniformity. Choose an integer $`m\ge1`$ with $`1/m\le\eta`$. When $`b\le n`$, use the two systems in the proof with $`E=4500m`$ and $`1600m`$ respectively. After subtracting the common height term, the remaining coefficient of $`h(A)`$ is $`1/m`$ in both systems. We have $`h(A)\le H+L`$ and $`r(A)\le R+2L`$. Outside the respective exceptional sets this gives

```math
(2-1/m)H-R\le 5L+C \quad\text{or}\quad
(2-1/m)H-R\le 6L+C_{r,s}
```

where $`r/s`$ is a fixed gap ratio in the second bound. On the exceptional sets use the divisibility and root arguments of the proof, since the left side is at most $`2H`$. Take a maximum over the finite list of ratios. For $`n<b`$ the left side is at most $`2L`$. Now $`L\le h(F)\le 2L`$ gives the claim.

For powerful entries with $`b\le n`$, take $`\eta=1/4`$ and $`C=\max(1,C_{1/4})`$. Since $`R\le\tfrac32(H+\log 2)`$, we get $`H\le 6\log 2+4C+8CL`$. As $`L\ge\log 2`$, the exponent $`1/(7+14C)`$ works at every index. The value of $`C`$ remains unspecified.

[MovingClosed.lean](../../lean/MovingClosed.lean) verifies the estimate and its application. Both arguments use the [same theorem on linear forms](../../docs/sources.md#the-arithmetic-input).
