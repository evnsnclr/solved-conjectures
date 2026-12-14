# Decidability of the real exponential field

[Tarski’s problem](README.md) · [Lean theorem](tarski/native/lean/Full.lean#L21-L23) · [Program theorem](tarski/program/Program.lean#L10-L40)

By [Evan Sinclair Smith](https://github.com/evnsnclr) ([ORCID](https://orcid.org/0009-0007-9097-275X)) · [BibTeX](CITATION.bib)

When does the line $`y=ax`$ meet the curve $`y=e^x`$? For positive slopes the answer can be written as a single sentence.

```math
\forall a\ \bigl(a>0\ \longrightarrow\
     ((\exists x\ \exp(x)=ax)\ \longleftrightarrow\ a\ge \exp(1))\bigr).
```

This sentence is true. For a positive slope any intersection has $`x>0`$, and the tangent inequality at 1 gives $`e^x\ge e x`$, so $`a\ge e`$. Conversely, if $`a\ge e`$, then $`e^x-ax`$ is positive at 0 and nonpositive at 1, so it has a zero in the closed interval.

Tarski asked for a single algorithm that answers **every** question in this language, however many quantifiers alternate and however deeply exponentials are nested.

## The assertion

**Theorem.** The first-order theory of
$`R=(\mathbb R,0,1,+,-,\cdot,\le,\exp)`$ is decidable.

The [Formal Conjectures statement](tarski/upstream/target.lean#L70-L76) uses the [language](tarski/upstream/FormalConjecturesForMathlib/ModelTheory/Real.lean) with unary negation and full exponentiation. There are no symbols naming arbitrary real constants. Its [definition of decidability](tarski/upstream/FormalConjecturesForMathlib/ModelTheory/Decidability.lean#L58-L68) asks for one total computable Boolean test for semantic consequence, correct on every sentence code. For the complete theory of $`R`$ this [amounts to testing truth in $`R`$](tarski/upstream/FormalConjecturesForMathlib/ModelTheory/Decidability.lean#L104-L108).

Macintyre and Wilkie proved the implication from real Schanuel in 1996. See [Macintyre’s later account](https://swc-math.github.io/aws/2003/03MacintyreNotes.pdf#page=22). [OpenAI’s Schanuel manuscript](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Schanuels-conjecture-December-11-2026/build/main.tex#L344-L376) already states the mathematical consequence for Tarski’s problem. We give the argument behind the formalization. It uses the definable completeness approach of [Berarducci and Gallinaro](https://arxiv.org/pdf/2603.08365v3), especially §§7 and 11–14, and ideas from [Wilkie](https://doi.org/10.1090/S0894-0347-96-00216-0), §§5 and 7. Here the two model comparisons work directly with the full exponential.

## 1. Two searches for one answer

Write $`D`$ for the following theory. Start with an ordered field and an increasing group isomorphism $`E`$ from its additive group onto its positive multiplicative group. Require $`E(x)\ge 1+x`$. Add **definable completeness**. Every nonempty definable subset of the line bounded above has a supremum. Each formula gives one axiom, universally quantified over its parameters. The [base](tarski/lead/Base.lean#L69-L83) and [scheme](tarski/lead/Interpret.lean#L68) both hold in $`R`$.

We need a computable test for membership in a set of axioms. [Generate](tarski/lead/Generate.lean#L99-L135) enumerates the scheme. At index $`i`$, prepend $`i`$ tautological antecedents to the sentence produced. Each step strictly increases the actual Gödel number. Thus an input code $`n`$ can only come from an index $`i\le n`$. This [padding argument](tarski/lead/Craig.lean#L32-L79) gives a recursive presentation with exactly the same models.

For a sentence $`\varphi`$, search in parallel for proofs of $`\varphi`$ and of $`\neg\varphi`$ from this presentation. The [effective completeness argument](tarski/upstream/R1.H3.lean#L4357-L4370) and [its application](tarski/lead/Root.lean#L20-L47) show that both sets

```math
P=\{\ulcorner\varphi\urcorner:D\models\varphi\},\qquad
N=\{\ulcorner\varphi\urcorner:D\models\neg\varphi\}
```

are recursively enumerable. They are disjoint since $`R\models D`$. For totality we must show that they cover all sentence codes. We will prove

```math
                      M\models D\quad\Longrightarrow\quad M\equiv R . \tag{1}
```

Here $`\equiv`$ means agreement on every first-order sentence. Lean checks the model comparisons in the universe `Type` used by the semantic test. No algorithm for comparing models is needed.

## 2. How to compare models

A **finite diagram** records the field operations, order and exponentials on a finite list, whenever the inputs and output are on the list. For an embedding $`A\hookrightarrow B`$, we want to copy every such diagram in $`B`$ back into $`A`$, fixing all listed elements of $`A`$. It suffices to reflect solvability of a single equation

```math
                         p(x,E(x))=0,\qquad p\in A[X,Y] . \tag{2}
```

Use one variable per entry, encode $`x<y`$ by $`u^2(y-x)=1`$, and sum the squares of the equations. Positive elements have [square roots](tarski/lead/Square.lean) by definable completeness. The [encoding](tarski/cuts/PolynomialDiagram.lean) allows all coefficients in $`A`$ as parameters in this comparison.

We use three facts. All embeddings preserve the ordered field operations and exponentiation.

1. Every model of $`D`$ is elementarily equivalent to one containing a copy of $`R`$.
2. **NoEscape.** Suppose a model of $`D`$ contains a copy of $`R`$. If (2) with real coefficients has a solution there, it has *some* solution there whose coordinates are bounded in absolute value by standard integers.
3. **TrueBack.** If $`A\models D`$ contains a copy of $`R`$ and $`A\hookrightarrow K\equiv R`$, then solvability of (2) in $`K`$ implies solvability in $`A`$.

To see the force of these statements, take any embedding $`A\hookrightarrow B`$ between models of $`D`$ admitting real copies. By NoEscape and [standard parts](tarski/cuts/BoundedBack.lean#L39), finite diagrams in $`B`$ copy back into $`R`$. Putting these maps together along an ultrafilter containing the sets of diagrams that include each given element gives an embedding $`B\hookrightarrow U`$ into an ultrapower of $`R`$. Thus $`U\equiv R`$. TrueBack applied to $`A\hookrightarrow B\hookrightarrow U`$ now copies diagrams from $`B`$ into $`A`$.

By [the same construction](tarski/cuts/Robinson.lean#L58), $`B`$ embeds into an ultrapower $`A^*`$ over the diagonal copy of $`A`$. This class of models is closed under ultrapowers. [Induction on formulas](tarski/cuts/Robinson.lean#L96-L140) makes every embedding in the class elementary. In the universal step, a statement true in $`A`$ holds in $`A^*`$ on the diagonal parameters. For an arbitrary argument in $`B`$, apply the induction hypothesis to its image under $`B\hookrightarrow A^*`$. The reverse direction uses the original embedding. Applying this to the real copy proves (1) by the first fact. See [the two comparisons together](tarski/lead/Passage.lean#L28-L99).

## 3. Regular solutions

Write $`F_i(x)=p_i(x,E(x))`$. A zero of a square system of $`n`$ equations in $`n`$ variables is *regular* if the matrix

```math
 J_{ij}=\left(\partial_{X_j}p_i+Y_j\,\partial_{Y_j}p_i\right)(x,E(x))
```

is invertible. We may restrict which $`Y_j`$ occur, leaving any number of ordinary variables. The tangent bound and addition law put every exponential secant slope between the endpoint values, so $`E'=E`$ in every model of $`D`$.

Two consequences of definable completeness matter even in a non-Archimedean field. Continuous definable functions attain [extrema on closed bounded definable sets](tarski/proof/Extreme.lean). A definable contraction of a closed cube into itself with factor $`1/2`$ has a [fixed point](tarski/lead/DefFixed.lean). Indeed the infimum of the displacement is zero, since applying the map halves any error bound. Points with displacement at most $`t`$ have diameter at most $`4t`$ in the maximum norm. Suprema of coordinate lower bounds for these nested sets give a point of displacement zero. Applying this to $`x\mapsto x-B(F(x)-b)`$ with $`B`$ the inverse Jacobian at the center gives a [local inverse](tarski/lead/Solve.lean) for nearby targets $`b`$. Polynomial divided differences and the secant bounds give the contraction estimate.

**Replacement lemma.** For a tuple in a model of $`D`$ and a coefficient subfield $`M`$, there is a regular tuple of the same length preserving every allowed polynomial equation over $`M`$ on the graph that held at the original tuple. This [works with any prescribed set of allowed exponentials](tarski/lead/RegularPassage.lean#L19-L33).

Start with the coordinate functions as rows. Replace them one by one by vanishing equations, keeping the determinant $`\Delta`$ nonzero. The current vanishing ideal is finitely generated. On its zero set with $`\Delta\ne0`$ minimize

```math
                   \sum_i x_i^2+\Delta^{-2},
```

then minimize the free coordinate $`x_k`$ among minimizers. A nonempty sublevel is closed and bounded after clearing $`\Delta^2`$, and excludes $`\Delta=0`$.

Suppose no vanishing relation at this point can replace row $`k`$ with nonzero determinant. The operator $`L`$ taking a polynomial to the determinant with that row replaced by its gradient then preserves the vanishing ideal. Along the [implicit curve](tarski/lead/Implicit.lean) varying $`x_k`$ with all other rows fixed, differentiation is $`L/\Delta`$. Finite ideal generators therefore satisfy a homogeneous linear differential system with zero initial data. They [remain zero locally](tarski/proof/GeneralPath.lean) by the mean value theorem applied on a short interval where the coefficient bound times the length and dimension is less than one. For the objective $`F/G`$, the polynomial $`(LF)G-F(LG)`$ vanishes at the minimum, hence along this curve. The objective stays constant, contradicting minimality of $`x_k`$. This proves the [replacement step](tarski/proof/GeneralRegular.lean) and hence the lemma.

## 4. Where Schanuel enters

Use [OpenAI’s Schanuel theorem](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Schanuel.lean#L11-L15) in its [real specialization](tarski/upstream/target.lean#L79-L105). For rationally independent real $`a_1,\ldots,a_r`$,

```math
          \operatorname{trdeg}_{\mathbb Q}\mathbb Q(a,e^a)\ge r .       \tag{3}
```

Pass from any model of $`D`$ to an [ultrapower](tarski/lead/Ultra.lean) in which every real is the standard part of an element bounded by a standard integer. Rational approximations suffice. Standard part takes a finite element to the real determined by its rational cut. It preserves sums and products and [commutes with exponentiation](tarski/lead/Residue.lean#L48-L90). Indeed for large standard $`n`$,

```math
           (1+x/n)^n\le E(x)\le(1-x/n)^{-n}.
```

Take standard parts and then real limits.

Given a finite tuple in $`R`$, find a nearby regular tuple over $`\mathbb Q`$ preserving all rational graph equations and strict comparisons between coordinates. The [real variant of §3](tarski/proof/RegularWitness.lean#L88-L117) uses the local flow of the cofactor vector field when no row replacement is possible. The vanishing ideal persists by uniqueness of the real differential system. The free coordinate has nonzero derivative, so it reaches a rational level nearby. Subtract this rational value to obtain the new vanishing row.

Choose a rational basis among the new arguments, of size $`r`$. Impose the [linear equations](tarski/proof/LinearConstraints.lean) expressing the others in that basis and complete their independent rows to an invertible Jacobian using original rows. Lift this system to a zero with the given standard part. For this [Newton step](tarski/proof/NewtonLift.lean#L124), lift the center and the inverse real Jacobian. Normalized differences of the Newton map have zero standard part in this residue class, giving the factor $`1/2`$ on a cube of infinitesimal radius. Twice the sum of absolute displacements at the center suffices for invariance.

Why does the lift satisfy *every* required equation? Its coordinate algebra over $`\mathbb Q`$, including the exponentials, has transcendence degree at most $`r`$ by the differential argument below and the imposed linear relations. Its standard-part image has degree at least $`r`$ by (3). A proper quotient of a finitely generated domain by a nonzero prime ideal strictly lowers transcendence degree. Thus [standard part is injective on this algebra](tarski/proof/DependentLift.lean#L37-L89). Every rational polynomial vanishing at the real tuple vanishes upstairs. The order comparisons also persist. Combining [finite copies](tarski/lead/Finite.lean) by an ultrafilter proves [the first fact](tarski/lead/Embedding.lean#L52-L63).

## 5. NoEscape and the extra dimension

Let $`M`$ be a subfield closed under $`E`$, and let $`F`$ be the field generated over $`M`$ by a regular tuple $`x`$ and the allowed $`y_i=E(x_i)`$. In the space of Kähler differentials $`\Omega_{F/M}`$, the forms

```math
                         \omega_i=y_i^{-1}dy_i-dx_i
```

span. Indeed, modulo their span, differentiating the equations gives $`J\,dx=0`$, so all coordinate differentials vanish in the quotient. Select $`h`$ of these forms as a basis. The corresponding inputs are rationally independent modulo $`M`$. An integer relation with sum in $`M`$ would exponentiate to a monomial in $`M`$ and logarithmic differentiation would give the same relation on the forms. In characteristic zero the dimension of this space is the transcendence degree. In particular,

```math
                    \operatorname{trdeg}_M F\le h .                  \tag{4}
```

See [RankSelection](tarski/cuts/RankSelection.lean). For the rational base in §4, use only relations with sum *zero*, whose monomial is 1. This gives the [bound by the imposed rational rank](tarski/proof/DependentRank.lean).

Call an element bounded if its absolute value is at most some member of $`M`$. The bounded elements of $`F`$ form a valuation ring. Write $`v`$ multiplicatively, so infinitesimals have value less than 1. Among the integer combinations of the selected inputs, the [bounded subgroup and the quotient](tarski/cuts/RankCoeffs.lean#L56) have ranks $`m,d`$ with $`m+d=h`$.

Suppose some coordinate is unbounded. The exponentials of lifts of $`d`$ independent quotient elements have multiplicatively independent values. Every nonzero combination $`w`$ of their arguments is unbounded. **There is one more independent value.** For $`d>0`$ choose a combination $`u`$ of slowest growth, including all cancellations. Only [finitely many Archimedean classes](tarski/cuts/RankMagnitude.lean#L30) occur since the largest term would dominate any proposed rational dependence between representatives of distinct classes. For each $`w`$ we have $`|u|\le k|w|`$ for some positive integer $`k`$. For each fixed $`n`$, the tangent bound applied at $`|w|/(n+1)`$ gives

```math
      E(|w|)\ \ge\ \left(1+\frac{|w|}{n+1}\right)^{n+1}.
```

This exceeds every $`M`$-multiple of $`|u|^n`$, excluding any [mixed value relation](tarski/cuts/RankValues.lean). If $`d=0`$, the unbounded coordinate itself supplies the extra value.

Suppose each bounded combination has a standard part in $`M`$, meaning an element differing from it by less in magnitude than every positive member of $`M`$. Subtract these parts from $`m`$ independent bounded combinations to get $`m`$ independent infinitesimals. For every integer combination $`a`$ of these, $`E(a)\in F`$ by the group law. The [Taylor estimate](tarski/cuts/RankTaylor.lean) gives, for every $`n`$,

```math
       v\left(E(a)-\sum_{j=0}^n a^j/j!\right)\le v(a)^{n+1}.
```

The [valuation inequality](tarski/lead/FiniteLevel.lean) states that the number of these independent infinitesimals **plus** the number of multiplicatively independent values bounds transcendence degree from below. It gives

```math
              \operatorname{trdeg}_M F\ge m+(d+1)=h+1 ,
```

contradicting (4). For $`M=R`$ all needed standard parts exist by real completeness. The [replacement lemma](tarski/proof/RegularTransfer.lean) therefore gives [NoEscape](tarski/lead/RealReflection.lean#L12-L20), even for a singular input.

### Why the two ranks add

Here are the main steps of the valuation inequality. The trivial valuation contributes zero to both counts. Otherwise [extend the valuation](tarski/lead/RankFinite.lean#L43) to an algebraic closure. Choose a nontrivial rank-one coarsening with a coefficient field $`C`$ containing the base, so that $`C`$ represents its residue field. The [choice](tarski/lead/TopLevel.lean#L95) minimizes the remaining transcendence degree over algebraically closed trivially valued intermediate fields. Missing residues would allow enlargement. Failure of rank one would allow a further proper coarsening turning a nonunit into a unit, again allowing enlargement.

At this scale take the kernel of the input residue map and the image of the value map. In $`C`$ take the image of the input map and kernel of the value map, with the original finer valuation restricted to $`C`$. [Taylor bounds pass to residues](tarski/lead/TaylorTransfer.lean). The [two rank splittings](tarski/lead/RankSplit.lean) and [induction on transcendence degree](tarski/lead/RankTower.lean) reduce the claim to rank one.

In [rank one](tarski/valued/AxValued.lean) the powers of any value above 1 are cofinal. Let $`\chi`$ be a homomorphism from the multiplicative value group to the additive group of $`C`$. On **any given finite list** of nonzero elements one can find a $`C`$-derivation $`\delta`$ satisfying

```math
           v\bigl(\delta z-\chi(v(z))z\bigr)<v(z).
```

A [maximal intermediate field](tarski/valued/AxRequest.lean#L74) admitting these finite requests [realizes every value](tarski/valued/AxFull.lean). Indeed, a missing value of infinite order modulo the field’s values has a transcendental representative. Prescribe its derivative and use distinct term values to prevent cancellation in polynomials. For finite order $`n`$, choose an $`n`$th root of a field element realizing the required power value and reduce to degrees below $`n`$. The derivative estimate on the power implies the one on the root since $`n`$ is a unit. Either adjunction would contradict maximality.

For [algebraic adjunctions](tarski/valued/AxAlgebraic.lean), induction on degree puts the roots of the derivative of a minimal polynomial in the field. Translate by a field element closer to the given root than any of these critical points or zero. Matching the leading value and residue of the error improves any approximation. [Differentiating the translated equation](tarski/valued/AxImplicit.lean) bounds the derivative of the remaining error. Once the field is algebraically closed, factor the finitely many rational functions in a proposed transcendental generator and [prescribe the derivative](tarski/valued/AxAdjoin.lean) on the closest linear factor.

For the infinitesimal inputs $`a_i`$ and their Taylor witnesses $`y_i`$, request accuracy on the inputs and [Taylor remainders](tarski/valued/AxTaylor.lean) of increasing order. The discrepancies $`\delta y_i/y_i-\delta a_i`$ become arbitrarily small in value. Yet a suitable weight detects the derivative of any nonconstant element after subtracting a residue representative if necessary. For representatives $`t_j`$ of independent values, a coordinate weight likewise detects any nontrivial combination of the $`dt_j`$ by isolating a term of largest value. Thus [no such differential lies in the span](tarski/valued/AxApprox.lean) of the discrepancies. [Duality](tarski/valued/AxRank.lean) shows that the derivations annihilating those forms exactly have common constants $`C`$. No nonzero integer combination of the inputs can belong to $`C`$, since it is a nonzero infinitesimal. [Ax’s differential theorem](https://annals.math.princeton.edu/1971/93-2/p03) therefore gives independence of the discrepancy forms themselves. The [formal argument](tarski/ax/Ax.lean) uses the [residue calculation](tarski/ax/AxResidue.lean) adapted from OpenAI’s proof library. This gives the asserted sum of ranks.

## 6. TrueBack with arbitrary parameters

Identify $`M`$ with its image in $`K\equiv R`$, where $`M\models D`$ contains a real copy. We prove that **every regular tuple over $`M`$ in $`K`$ belongs to $`M`$**. [Induct](tarski/lead/SlotInduction.lean) on the number of coordinates whose exponentials are allowed, simultaneously for all such pairs and all tuple lengths.

With none allowed, (4) makes the tuple algebraic. There are [no new ordered algebraic elements](tarski/lead/PolynomialBack.lean#L32). Otherwise take a polynomial of least degree witnessing one. Remove any root already in $`M`$. By the intermediate value property we can orient the polynomial to be positive throughout $`M`$. Enclose the alleged root between two points of $`M`$, possible by algebraicity. The nonpositive minimum in $`K`$ on that interval is interior, hence is a root of the lower-degree derivative and belongs to $`M`$, a contradiction.

### A curve with one fewer exponential

Replace $`E(x_j)`$ by $`z=w+c x_j`$, leaving the single equation $`g=z-E(x_j)=0`$ to restore later. Let $`J`$ be the determinant of the modified rows in the old columns and $`D_0`$ the original determinant polynomial with $`z`$ substituted. At the original solution take $`w=E(x_j)-cx_j`$. There $`J`$ is affine in $`c`$ and at $`c=E(x_j)`$ equals the original nonzero determinant. Thus [one of 0 and 1 works](tarski/proof/SignedShearJac.lean). Include the [two equations](tarski/proof/SignedGuards.lean)

```math
                       uD_0=1,\qquad vJ^2=1 .
```

The resulting [closed curve](tarski/proof/SignedProjection.lean) uses one fewer exponential. Its determinant completed by the coordinate $`w`$ is $`H=JD_0J^2\ne0`$, so $`w`$ is a local parameter everywhere. At every zero of $`g`$, completing instead by $`g`$ gives $`D_0^2J^2>0`$.

Write $`\rho`$ for the sum of squares of all coordinates, including the added ones. The following sections are finite and descend when defined over $`M`$.

* Fibers of $`w`$ are regular by the determinant calculation.
* [Sphere sections](tarski/proof/SignedLevel.lean) and [critical points of $`\rho`$](tarski/cuts/RadialCritical.lean) admit regular presentations even at tangencies. Otherwise the invariant ideal argument of §3 gives a closed locus through the point with local paths varying $`w`$. The radius is constant along these paths, by the sphere equation or by vanishing of its derivative. Maximize $`w`$ on the locus intersected with the given sphere to obtain a contradiction.
* A level of a polynomial function $`b`$ on the curve using the remaining exponentials, disjoint from the radial critical locus, also consists of regularly presentable points. Otherwise minimize $`\rho`$ on the invariant locus to obtain a radial critical point on that level.

Induction gives descent. To see [finiteness](tarski/proof/SignedFinite.lean), infinitely many distinct points would give a fresh one in a nonprincipal ultrapower of $`K`$. Apply the same induction to the pair consisting of $`K`$ and its ultrapower. The new point must descend to $`K`$, which is impossible. This proves [pointwise finiteness](tarski/proof/SignedSections.lean) even for sphere parameters in $`K`$.

### Ruling out escape

Let $`y`$ be the point on the curve over the original regular tuple, so $`g(y)=0`$. If a coordinate of the original tuple were unbounded over $`M`$, we would have $`T=\rho(y)`$ above all of $`M`$. For $`b(y)`$ bounded, we need its standard part in $`M`$. The [radial argument](tarski/cuts/RadialPart.lean) uses just one finite set of values,

```math
                    B=\{b(z): z\text{ on the curve},\ \rho(z)=T\}.
```

For an interval with endpoints in $`M`$ avoiding the finitely many $`b`$-values of radial critical points, ask in $`M`$ whether points with $`b`$ in the interval have arbitrarily large $`\rho`$. Above the critical and endpoint sections, any nonempty [closed shell](tarski/cuts/RadialShell.lean) in this interval reaches both bounding spheres. Otherwise an extremum of $`\rho`$ would be critical. Taking upper sphere $`T`$ and arbitrarily large lower sphere in $`M`$ gives two implications. Every interval containing $`b(y)`$ in its interior passes the test, by descent on the lower sphere. Every passing interval meets $`B`$, by reaching the upper sphere.

If $`b(y)`$ had no standard part, its cut in $`M`$ would have neither a greatest lower nor a least upper member. Around that cut avoid the exceptional values. Shrink the right endpoint until it excludes each element of $`B`$ lying above some upper member. Now a varying left endpoint passes exactly on the lower side of the cut. This [definable cut](tarski/cuts/RadialCut.lean) would have a supremum in $`M`$, a contradiction. Applying this to [bounded integer combinations](tarski/cuts/RadialForms.lean) gives precisely the standard parts needed in §5. All regular tuples of this complexity are therefore bounded.

### A count that locates the missing coordinate

Let $`q=w(y)`$. Restoring $`g=0`$ makes $`y`$ regular with the original number of exponentiated coordinates. For $`a\in M`$ distinct from $`q`$, adjoining $`1/(q-a)`$ preserves regularity and uses no extra exponential. Its bound gives [an element of $`M`$ strictly between $`a`$ and $`q`$](tarski/proof/SignedWide.lean). Truncate the curve at $`\rho\le r`$ with $`r\in M`$ above $`\rho(y)`$ and avoiding the finite list of radii in the $`q`$-fiber. All boundary points descend. We can therefore [bracket $`q`$](tarski/proof/SignedBoundary.lean) by an interval over $`M`$ avoiding boundary projections.

Count each point of a truncated fiber with weight 1 if $`g\ge0`$, and otherwise with weight 2 for $`H>0`$ and 0 for $`H<0`$. At a zero the derivative $`dg/dw=D_0^2J^2/H`$ has sign $`H`$. Thus both orientations give [a decrease](tarski/proof/SignedSigns.lean).

| Sign of $`H`$ | Just left | At the zero | Just right |
| --- | ---: | ---: | ---: |
| Positive | 2 | 1 | 1 |
| Negative | 1 | 1 | 0 |

The [local charts cover nearby fibers](tarski/proof/SignedCover.lean) by definable compactness. Otherwise the nested closed sets outside these charts projecting within distance $`t>0`$ of the given fiber parameter would have a common point on that fiber. Hence the total count is locally nonincreasing and drops across $`q`$, even at simultaneous crossings. Each fixed integer threshold is definable by exhibiting that many distinct tagged points. A [supremum argument](tarski/proof/SignedCut.lean) makes the decrease global. Since fibers over $`M`$ descend, the counts there agree. A threshold separating the two sides of the jump defines a cut in $`M`$. Its supremum must equal $`q`$ by the separation just proved. The whole fiber now descends. This finishes the induction and, by regular replacement, [TrueBack](tarski/lead/TrueReflection.lean#L13-L32).

## 7. One program for all inputs

By (1), $`P`$ consists exactly of the true sentence codes. If $`V`$ denotes the [computably recognizable range](tarski/upstream/R1.H1.lean#L896-L912) of the sentence encoding, injectivity gives

```math
                       \mathbb N\setminus P=N\cup(\mathbb N\setminus V).
```

Both $`P`$ and its complement are recursively enumerable. Post’s theorem gives a total computable test. Concretely, reject malformed codes and interleave the two proof searches on a valid code until one succeeds. The [public R1 reduction](tarski/upstream/R1.lean#L58-L97) and parser are due to justusklocke-cloud. The proof search is due to ovolee37. The [formalization of R1’s H2 premise](tarski/lead/Root.lean#L49-L64) supplies the recursive axiomatization with the required consequences.

[Full.lean](tarski/native/lean/Full.lean#L13-L23) applies this formalization of the Macintyre–Wilkie implication to real Schanuel, [transported](tarski/native/lean/RawBack.lean) along an [isomorphism of complete ordered exponential fields](tarski/native/lean/CrossIso.lean). This proves the stated unconditional theorem. $`\square`$

The original theorem constrains the Boolean answer only on valid inputs. [Program.lean](tarski/program/Program.lean#L15-L40) combines that test with `OMA.solutionParser` and converts the conjunction to a natural number. Its `exists_total_program` gives **one** `Nat.Partrec.Code` whose evaluation is defined on every natural number and returns 1 precisely on true sentence codes. False sentences and malformed inputs receive 0. This is an existence proof with no extracted executable or runtime bound.
