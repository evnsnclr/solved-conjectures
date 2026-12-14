# Two rational powers of distinct primes

**Theorem.** Let $p$ and $q$ be distinct primes and let $x$ be real. If $p^x$ and $q^x$
are rational, then $x$ is an integer.

This is the question asked by L. Alaoglu and P. Erdős in [*On highly composite and
similar numbers*, p. 449](https://users.renyi.hu/~p_erdos/1944-03.pdf#page=3).
We take the real-exponent reading specified by the [Formal Conjectures statement](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/Wikipedia/ColossallyAbundantNumber.lean#L177-L185).
The application to consecutive colossally abundant numbers is a separate question.

This conditional argument appears in [Lagarias, p. 5 and footnote 2](https://arxiv.org/pdf/math/0008177v2#page=5). The logarithm argument needs distinct primes, as in the original question.

## Proof

Use the ordinary complex four exponentials theorem in [OpenAI, *Schanuel's
conjecture*, Corollary 1.3](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Schanuels-conjecture-December-11-2026/build/main.tex#L281-L290).
It asserts that for two pairs $(u_1,u_2)$ and $(v_1,v_2)$ of complex numbers,
each pair linearly independent over $\mathbb Q$, at least one $\exp(u_i v_j)$
is transcendental over $\mathbb Q$. This is the substantive input.

The numbers $\log p,\log q$ are linearly independent over $\mathbb Q$.
Indeed, clearing denominators in any rational relation and exponentiating gives
$p^m q^n=1$ for integers $m,n$. Taking the $p$- and $q$-adic valuations in
$\mathbb Q^\times$ gives $m=n=0$.

Suppose $x$ were irrational. Then $1,x$ are also linearly independent over
$\mathbb Q$. Regard both pairs as complex numbers via the real embedding.
Since the prime bases are positive, the matrix of exponentials is

```math
\begin{pmatrix}
\exp(\log p) & \exp(x\log p) \\
\exp(\log q) & \exp(x\log q)
\end{pmatrix}
=
\begin{pmatrix}
p & p^x \\
q & q^x
\end{pmatrix}.
```

All four entries are rational. This contradicts the theorem, so $x$ is rational.

Write $x=a/b$ for $a\in\mathbb Z$ and $b\in\mathbb Z_{>0}$. Put $r=p^x$,
a nonzero rational. Then $r^b=p^a$. The normalized valuation $v_p$ on
nonzero rationals takes integer values, with $v_p(p)=1$. Thus

```math
b\,v_p(r)=a, \qquad x=v_p(r)\in\mathbb Z.
```

This step allows $a<0$ and $a=0$. In particular there is no positivity
hypothesis on $x$. $\square$

## Lean correspondence

The [main theorem](lean/AlaogluErdos.lean) applies [the reduction](lean/AE/Reduction.lean) to [four exponentials](lean/AE/H1.lean) and the [original rational step](lean/AE/Original.lean). The latter clears denominators, uses unique factorization and handles negative exponents by inversion. The [alternate proof](lean/CurrentProof.lean) uses [the signed valuation argument](lean/AE/Current.lean) given above. Both have the full statement with no transcendence hypothesis.

[Sources and contributions](SOURCES.md) · [Verification](REVIEW.md) · [Result](README.md)
