# From Hilbert sampling and strong Bombieri–Lang to plane equations

All local declarations below are in `MO21003`. The [question and sources](Sources.md)
and [geometric argument](PROOF.md) give the mathematical context.
`Binary` abbreviates `MvPolynomial (Fin 2) ℚ`, and `atPair f` unfolds to the
exact function of the frozen statement. No restriction is placed on the
support or degree of `f`.

## One equation suffices

Fix $a,b\in\mathbb Q$ with $a\ne b$. Suppose $f$ is injective and there are
arbitrary functions $x,y:\mathbb Q\to\mathbb Q$ satisfying

$$
 f(x(t),y(t))=\frac{a+b t^4}{1+t^4}
$$

outside a finite set. [`inverse_dense_fourth`](Density.lean) proves that
every polynomial $H$ vanishing on those pairs outside a finite set is
identically zero. Each exceptional set may be different. Surjectivity supplies
the choices of $x,y$ when $f$ is a bijection.

1. [`Sampler.lift_sampled_coordinate`](SampleLift.lean) clears the leading coefficient
   of an arbitrary nonzero relation in $\mathbb Q[T][Z]$ by integral
   normalization. A constant relation cannot vanish on the sample by
   `Sample.inj`. Lifting the new monic equation by `Sample.lift` and dividing
   by the leading coefficient gives a rational function on the sample.
2. [`Sampler.rational_of_algebraic`](Density.lean) expresses this as relative
   algebraic closure of the parameter field inside the field of germs.
   A relation between the two coordinates makes each one algebraic over their
   transcendental polynomial value. Both then belong to the parameter field.
   The corresponding rational functions agree with the inverse coordinates
   on the **same ultrafilter**, which suffices to conclude a rational identity.
   There is no claim that each chosen branch agrees cofinitely.
3. [`no_fourth_lift`](Descent.lean) rules out that identity. The more general
   `inverse_dense` takes a rational cover, a proof that it avoids finite sets
   cofinitely, and a proof that no rational lift exists.
4. For the identity parameter, `inverse_embedding` embeds $\mathbb Q(X,Y)$
   into the same field of germs, taking $f$ to the sampled parameter.
   Hence `relatively_closed` proves that $\mathbb Q(f)$ is relatively
   algebraically closed in $\mathbb Q(X,Y)$ for a bijection. This argument
   uses both parts of bijectivity. [`Primitive.lean`](Primitive.lean) studies
   the stronger surjectivity-only statement by a different route.

On the geometric side, [`weakBombieriLang_of_strong`](WeakBL.lean) uses
`Setup` to convert `GeneralType π ∅` to `Pair π ∅` and show the exceptional
set is closed and proper. The finiteness clause in `StrongBombieriLang` adds
only finitely many rational sections outside it. Their images are closed and
miss the generic point in positive dimension. [`ClosedBL.lean`](ClosedBL.lean)
supplies both named OpenAI inputs. [`equation_of_model`](Projection.lean)
then produces one nonzero plane equation given `HasModel`. This final premise
requires a geometric construction. Neither sampler nor weak Bombieri–Lang
constructs the model.

## Additional dependency pins and checks

Upstream [openai/math](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean)
uses Lean 4.34.1 and [pins Mathlib](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/lake-manifest.json)
at `d13f23b723b8a846827a245b89c10fc7d3f11612`. In addition to the
[Vojta.Main import closure](openai.json), the sampler uses the following two
OpenAI files under `lean/OAI/NumberTheory/Transcendence/`, in build order.

| File | SHA-256 |
| --- | --- |
| [Modularity/Switch/Interpolation.lean](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Modularity/Switch/Interpolation.lean) | `538a2959e299e6f157afc4404ae5171fb5bef667e4a84c74b33e545fd0c65f03` |
| [PeriodRelations/Hilbert/Sampling.lean](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/PeriodRelations/Hilbert/Sampling.lean) | `41f43fa0ae095060c2b03cb27563a3fe236eaf3382ea01a902d0324d03a2f153` |
