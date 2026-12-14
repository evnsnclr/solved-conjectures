# Consecutive superior highly composite numbers have prime ratio

Let $d(k)$ count positive divisors. For each real $t>0$ take the **largest**
positive integer maximizing $d(k)/k^t$. List the distinct integers obtained,
in increasing order, as $N_0,N_1,\ldots$. Then

$$
\forall j\in\mathbb N\quad \exists\text{ a prime }p\quad N_{j+1}=pN_j.
$$

The largest-maximizer convention is exactly [Ramanujan §32](https://zenodo.org/records/1433496/files/article.pdf#page=43).
His [§36](https://zenodo.org/records/1433496/files/article.pdf#page=46) asserts the result. The issue raised by
[Carlos on MathOverflow](https://mathoverflow.net/questions/281938/is-the-ratio-of-two-consecutive-superior-highly-composite-numbers-a-prime)
is whether two distinct primes can enter at once. They cannot. The proof
uses the [proved two-prime theorem](lean/AlaogluErdos.lean) asked for by
[Alaoglu and Erdős](https://combinatorica.hu/~p_erdos/1944-03.pdf#page=3).

## Proof

Write $v_p(n)$ for the exponent of $p$ in $n$. The score factors into
local scores $f_p(i)=(i+1)/p^{it}$ at $i=v_p(n)$. For $a\ge1$ the step
from $a-1$ to $a$ has ratio $(a+1)/(a p^t)$. It is nondecreasing in score
precisely when $a\le 1/(p^t-1)$. Thus the last maximizing exponent is

$$
e_p(t)=\left\lfloor\frac{1}{p^t-1}\right\rfloor,
\qquad M(t)=\prod_p p^{e_p(t)}.
$$

Only $p\le2^{1/t}$ contribute. Every positive integer has score at most
that of $M(t)$. A larger integer must exceed one of these exponents, since
otherwise it divides $M(t)$. Its score is strictly smaller. This proves
existence and identifies the largest maximizer, including all ties.
Consequently the required set is precisely the range of $M$.

For a prime $p$ and $a\ge1$, put

$$
T(p,a)=\frac{\log((a+1)/a)}{\log p}.
$$

Then $e_p(t)\ge a$ exactly when $t\le T(p,a)$, and $e_p(T(p,a))=a$.
In particular $M(T(2,a))$ is divisible by $2^a$, so the set is infinite.
For $t>1$ we have $M(t)=1$ and $M(1)=2$. The first ratio is included.

**No double threshold.** If $t=T(p,a)=T(q,b)$ with distinct primes,
both $p^t=(a+1)/a$ and $q^t=(b+1)/b$ are rational. The two-prime theorem
gives $t\in\mathbb Z$. As $t>0$, this gives
$2\le p\le p^t\le2$ and $2\le q\le q^t\le2$, contrary to $p\ne q$.

**Consecutiveness.** Let $m=M(\alpha)<M(\beta)=n$ be consecutive.
The exponents are nonincreasing in the parameter, so $\beta<\alpha$
and $m\mid n$. Among the nonempty finite set of primes whose exponent
increases, choose $p$ maximizing $T(p,v_p(m)+1)$ and call this maximum
$t$. We have $\beta\le t<\alpha$, hence $m\mid M(t)\mid n$.
The exponent of $p$ in $M(t)$ is exactly $v_p(m)+1$. Thus $M(t)>m$
and consecutiveness forces $M(t)=n$. Every other increasing prime $q$
would have $T(q,v_q(m)+1)\ge t$ and therefore equality by maximality.
The preceding argument excludes this. Only $p$ changes, by one, so
$n=pm$. $\square$

## How the Lean proof separates the two cases

The displayed proof treats all positive thresholds at once. The pinned
[reduction R1](lean/MO/R1.lean) already handles
positive rational $t=r/s$. Clearing powers gives
$p^r a^s=(a+1)^s$. Coprimality forces $a=1$, then $p=2$ and $r=s$.
For irrational $t$, [H3](lean/MO/H3.lean) constructs the two rational
witnesses explicitly. The integer supplied by the two-prime theorem
contradicts irrationality. The [root](lean/RamanujanMO.lean) applies R1
to this lemma and the [existence](lean/MO/H1.lean) and
[necessity](lean/MO/H2.lean) proofs. Its proof of infinitude and the
inverse counting rule for `Nat.nth` justify every natural index.

There is a separate [converse](lean/Obstruction.lean). At a double
threshold $t$ the qualifying number $M(t)>1$ has a predecessor,
since $1$ qualifies. That predecessor must have parameter $u>t$ and
strictly smaller exponents at both primes. A single prime multiplier
cannot produce both increases. Thus the ratio assertion is equivalent
to absence of double thresholds, and also to R1.H3 because R1 proves
rational rigidity. This equivalence concerns the special quotients
$(a+1)/a$. No converse to the general two-prime theorem is needed or claimed.

## Input and credit

The transcendence input is [OpenAI's ordinary complex four exponentials
theorem](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Exponential/FourExponentials.lean#L31-L34).
For irrational $t$, the pairs $(\log p,\log q)$ and $(1,t)$ are each
linearly independent over $\mathbb Q$, the former by unique factorization.
At least one of $p,q,p^t,q^t$ must therefore be transcendental. The local
two-prime proof uses [@LordMike's reduction](lean/AE/Reduction.lean) and
[@ppleskov's rational-exponent argument](lean/AE/Original.lean). This is a
proof using the transcendence result. It supplies no elementary substitute.

[@Dugongue](https://github.com/lefttosolve2/open-math-agents/pull/7994)
formalized the MO statement. @julianibarz supplied
[R1](https://github.com/lefttosolve2/open-math-agents/pull/89163),
[H1](https://github.com/lefttosolve2/open-math-agents/pull/89169) and
[H2](https://github.com/lefttosolve2/open-math-agents/pull/89202).
The R1 pull request names the OEIS reduction file as the source of the
rational rigidity argument. [PR 33999](https://github.com/lefttosolve2/open-math-agents/pull/33999)
identifies @Gallium71 as its contributor.

Evan Sinclair Smith directed the investigation with OpenAI Codex. The work
includes H3, the composition, the converse and verification. See the
[formal sources and credits](lean/README.md#sources-and-modifications).
No priority or external acceptance is claimed.
