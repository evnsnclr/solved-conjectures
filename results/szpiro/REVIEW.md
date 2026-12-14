# Review of the Szpiro proof

[Theorem](lean/Root.lean) · [Proof](PROOF.md) · [Checks](VERIFY.md) · [Attribution](NOTICE)

On 14 December 2026 a Codex reviewer who wrote none of the Lean code or checkers challenged the argument and the source mapping. The reviewer first read the question, reduction and sources without the team’s drafts. Later passes included the proof, contributor reports and machine records. This summary covers that internal review.

## Small primes

The reviewer challenged the substitution of $N$ for the full conductor in the classical radical estimate. The curve

$$
y^2=x^3-756x+432
$$

has $\Delta=2^{13}3^{11}19$. At 2 an improvement would give $v_2(c_4)=2$, impossible since an integral equation has $c_4$ odd for odd $a_1$ and divisible by 16 otherwise. At the other primes the discriminant orders are below 12. Here $N=684$, the primitive sum is $1+342=343$, the radical is $798$ and the common divisor is $g=2^{18}3^{12}$. Thus $798g=12|c_4c_6|N$, exceeding the proposed multiplier of six.

The [proof](lean/Content.lean) allows a multiplier of $6^4$. The reviewer checked the local order bounds, signs, both vanishing invariants, the empty conductor product, and the choice of a uniform positive constant before the curve. The example explains the need for small-prime care. The divisibility proof applies to every model in the theorem.

## Correspondence and checks

The reviewer compared the statement and conductor text to the upstream input, checked the direction of local minimality, inspected the abc proof dependency and reviewed the two negative controls. Both the changed exponent and the changed additive prime power were rejected. The [reference](lean/Reference.lean) was extracted separately from the pinned statement and imports only Mathlib.

The reviewer matched the 507 upstream source blobs and primary objects, the nine local Lean input hashes, the checker inputs and the recorded results. The reviewer examined the first failed comparison and the corrected comparison using the same proof export. The [verification notes](VERIFY.md) explain why the detached reference uses theorem type position. The reviewer checked the producer’s records without repeating the kernel runs and found no outstanding objection to the standalone theorem. These checks do not establish priority, external peer review or acceptance by Left to Solve.
