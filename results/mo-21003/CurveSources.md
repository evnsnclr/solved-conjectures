# Riemann–Roch for the two low-genus cases

On 14 December 2026 I inspected Guanghao Li's [riemann-roch-function-fields](https://github.com/vaca22/riemann-roch-function-fields/tree/dbca5beed1da77e2ecd1eec207d0451fa57e8aa6)
at public `main` revision `dbca5beed1da77e2ecd1eec207d0451fa57e8aa6`
([credit and Apache 2.0 license][credit]). The [port](curve/rr.patch) adapts six of the
[sixteen required modules](curve/rr.json) to Lean 4.34.1. [Chart](curve/Chart.lean)
and [RRSmall](curve/RRSmall.lean) now apply the core theorem directly.

## Applicability to the pencil

Write $k=\mathbb Q(f)$ and $K=\mathbb Q(X,Y)$. The
[`FunctionField.Chart.riemann_roch` statement][rr] works over an arbitrary
field of constants. Its hypotheses include the following.

* [`IsFullConstantField k K`][full] asks that each element algebraic over
  $k$ be the image of an element of $k$. [`Primitive.closure`](GeometricField.lean#L246)
  gives this with the equality reversed.
* Choose a separating parameter $t$. Give $K$ compatible algebra structures
  over $k$, $k[T]$ and $k(T)$, including both scalar towers in the statement,
  [finite dimension over $k(T)$][ff] and separability. Characteristic zero
  handles separability once the finite extension is constructed. The
  parameter and these instances need to be supplied for this pencil.
* The [degree of a place][place] is the residue field dimension over $k$.
  [Divisor degree and the product formula][degree] use these weights.
  No algebraic closure of $k$ or rational place is required. The
  [intrinsic genus agrees with chart genus][genus].

## Degree at most two

The following deduction from Li's theorems yields the
first alternative of [`PencilCases`](Trichotomy.lean).

1. In genus zero take a [canonical divisor][canonical] $W$. By
   [`deg_canonical` and `ell_eq_of_deg_ge`][dimensions],
   $\deg(-W)=2$ and $\ell(-W)=3$. Use
   [`exists_effective_add_principal_of_ell_pos`][effective] to obtain
   $D=-W+(z)\ge 0$. Its degree remains two and $\ell(D)=3$.
2. Since [`ell_zero`][zero] gives $\ell(0)=1$, some $u\in L(D)$ lies
   outside $L(0)$, hence outside $k$. Full constants makes $u$
   transcendental. By [the principal divisor inequality][ineq] with
   $D_0=0$, $-(u)\le D$. Effectivity bounds the
   [polar divisor][polar] $\max(0,-(u))$ by $D$.
3. [`finiteDimensional_rationalSubfield`][finite] gives a positive
   extension degree. [`finrankAdjoin_le_deg_polar`][bound] gives
   $[K:k(u)]\le\deg (u)_\infty\le2$ by [monotonicity][mono].
   Its [`rationalSubfield`][subfield] is the same simple adjoin used by
   [`projectionField`](Quadratic.lean). This avoids assuming a rational
   point on a genus-zero curve.

In genus one, any degree-two divisor **over the original $k$**
also suffices. Riemann's inequality gives at least two sections. Adding
the principal divisor of a nonzero section gives an effective
representative. Steps 2 and 3 apply.
A degree-one or degree-two place supplies such a divisor. The canonical
divisor now has degree zero, so the preceding genus-zero construction
does not supply one.

## Genus one after extending constants

Li's [elliptic curve hypotheses][ellhyp] include a Weierstrass model and
its coordinate fraction field. [`genus_eq_one` and `picTorsor`][ell]
go from that model to genus one and an equivalence between degree-one
places and the class group of the coordinate ring. They do not construct
the model from genus one. Searching the 37 Lean files for constant extension,
base change, genus, degree-one places and Galois actions, I found no general
transport of genus and divisor theory along a finite extension of constants.

The initial geometric approach for the other genus-one pencils required building
[`GenusOneChart`](GenusOne.lean) or an equivalent descent. A point over
a finite Galois extension of $k$ would give an origin there. One still needs
the genus-one group structure, its affine Galois action, nonconstancy of
positive multiples of the generic point and the equivariant affine
coordinates away from constants. A small projection after extending
constants alone does not give a small projection over $k$.

The [residual point argument](curve/Residual.md) avoids this transport.
It constructs a nonidentity endomorphism of the generic function field
using its Riemann–Roch spaces over the original field.
See the [Lean assembly](curve/Residual.lean).

## Version boundary

The [toolchain][lean] is Lean 4.31.0, with
[Mathlib v4.31.0][manifest] at `fabf563a7c95a166b8d7b6efca11c8b4dc9d911f`.
I found all 72 distinct direct Mathlib import paths in the local 4.34.1
source tree. This only checks paths. Compiled objects cannot be reused
across these Lean versions. Subsequent runs rebuilt the 16 source modules used here and checked the
pencil-specific deductions. The core theorem and the polar bound are
imported. Neither the upstream corollaries file nor any elliptic curve
module is imported. The patched library emits some deprecation warnings.
The local proof modules compile with warnings as errors.

[credit]: https://github.com/vaca22/riemann-roch-function-fields/blob/dbca5beed1da77e2ecd1eec207d0451fa57e8aa6/README.md#license
[lean]: https://github.com/vaca22/riemann-roch-function-fields/blob/dbca5beed1da77e2ecd1eec207d0451fa57e8aa6/lean-toolchain
[manifest]: https://github.com/vaca22/riemann-roch-function-fields/blob/dbca5beed1da77e2ecd1eec207d0451fa57e8aa6/lake-manifest.json#L4-L13
[ff]: https://github.com/leanprover-community/mathlib4/blob/fabf563a7c95a166b8d7b6efca11c8b4dc9d911f/Mathlib/NumberTheory/FunctionField.lean#L55-L65
[rr]: https://github.com/vaca22/riemann-roch-function-fields/blob/dbca5beed1da77e2ecd1eec207d0451fa57e8aa6/RiemannRoch/RiemannRochTheorem/Basic.lean#L20-L35
[full]: https://github.com/vaca22/riemann-roch-function-fields/blob/dbca5beed1da77e2ecd1eec207d0451fa57e8aa6/RiemannRoch/Basic.lean#L41-L57
[place]: https://github.com/vaca22/riemann-roch-function-fields/blob/dbca5beed1da77e2ecd1eec207d0451fa57e8aa6/RiemannRoch/FunctionField/Divisor.lean#L43-L54
[degree]: https://github.com/vaca22/riemann-roch-function-fields/blob/dbca5beed1da77e2ecd1eec207d0451fa57e8aa6/RiemannRoch/FunctionField/Divisor.lean#L533-L539
[genus]: https://github.com/vaca22/riemann-roch-function-fields/blob/dbca5beed1da77e2ecd1eec207d0451fa57e8aa6/RiemannRoch/CoordinateFree/RiemannRoch.lean#L134-L145
[canonical]: https://github.com/vaca22/riemann-roch-function-fields/blob/dbca5beed1da77e2ecd1eec207d0451fa57e8aa6/RiemannRoch/WeilDifferential/Basic.lean#L708-L719
[dimensions]: https://github.com/vaca22/riemann-roch-function-fields/blob/dbca5beed1da77e2ecd1eec207d0451fa57e8aa6/RiemannRoch/RiemannRochTheorem/Corollaries.lean#L43-L57
[effective]: https://github.com/vaca22/riemann-roch-function-fields/blob/dbca5beed1da77e2ecd1eec207d0451fa57e8aa6/RiemannRoch/RiemannRochTheorem/Corollaries.lean#L81-L103
[zero]: https://github.com/vaca22/riemann-roch-function-fields/blob/dbca5beed1da77e2ecd1eec207d0451fa57e8aa6/RiemannRoch/RRspace/Basic.lean#L864-L891
[ineq]: https://github.com/vaca22/riemann-roch-function-fields/blob/dbca5beed1da77e2ecd1eec207d0451fa57e8aa6/RiemannRoch/Genus/Basic.lean#L80-L95
[polar]: https://github.com/vaca22/riemann-roch-function-fields/blob/dbca5beed1da77e2ecd1eec207d0451fa57e8aa6/RiemannRoch/Genus/Polar.lean#L72-L99
[finite]: https://github.com/vaca22/riemann-roch-function-fields/blob/dbca5beed1da77e2ecd1eec207d0451fa57e8aa6/RiemannRoch/Genus/Polar.lean#L580-L588
[bound]: https://github.com/vaca22/riemann-roch-function-fields/blob/dbca5beed1da77e2ecd1eec207d0451fa57e8aa6/RiemannRoch/Genus/Polar.lean#L659-L674
[mono]: https://github.com/vaca22/riemann-roch-function-fields/blob/dbca5beed1da77e2ecd1eec207d0451fa57e8aa6/RiemannRoch/FunctionField/Divisor.lean#L622-L633
[subfield]: https://github.com/vaca22/riemann-roch-function-fields/blob/dbca5beed1da77e2ecd1eec207d0451fa57e8aa6/RiemannRoch/Genus/Polar.lean#L427-L429
[ellhyp]: https://github.com/vaca22/riemann-roch-function-fields/blob/dbca5beed1da77e2ecd1eec207d0451fa57e8aa6/RiemannRoch/CoordinateFree/EllipticCurve.lean#L25-L43
[ell]: https://github.com/vaca22/riemann-roch-function-fields/blob/dbca5beed1da77e2ecd1eec207d0451fa57e8aa6/RiemannRoch/CoordinateFree/EllipticCurve.lean#L86-L100
