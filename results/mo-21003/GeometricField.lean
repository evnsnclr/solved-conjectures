import Primitive
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Polynomial.IsIntegral
import Mathlib.RingTheory.TensorProduct.Nontrivial
import Mathlib.LinearAlgebra.TensorProduct.Finiteness
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.FieldTheory.LinearDisjoint
import Mathlib.AlgebraicGeometry.Geometrically.Integral

/-!
# Geometric integrality over the pencil field

Finite extensions in characteristic zero are simple. The minimal polynomial
of a primitive element stays irreducible because any monic factor has
algebraic coefficients. Relative algebraic closure puts them back in the
base field.
-/

open Polynomial TensorProduct Algebra.TensorProduct

namespace MO21003
noncomputable section
namespace BaseChange

variable {F K : Type} [Field F] [Field K] [Algebra F K]

private theorem irreducible_map
    (hc : ∀ z : K, IsAlgebraic F z → z ∈ Set.range (algebraMap F K))
    {p : Polynomial F} (hm : p.Monic) (hi : Irreducible p) :
    Irreducible (p.map (algebraMap F K)) := by
  have hne : p.map (algebraMap F K) ≠ 1 := by
    intro h
    exact hi.ne_one (Polynomial.map_injective _ (algebraMap F K).injective (by simpa using h))
  apply ((hm.map _).irreducible_iff_lt_natDegree_lt hne).mpr
  intro q hq hd hdv
  have hl : q ∈ Polynomial.lifts (algebraMap F K) := by
    apply (lifts_iff_coeff_lifts q).mpr
    intro n
    exact hc _ (isIntegral_coeff_of_dvd p q hm hq hdv n).isAlgebraic
  obtain ⟨r,rfl⟩ := (mem_lifts q).mp hl
  rw [natDegree_map, natDegree_map] at hd
  exact (hm.irreducible_iff_lt_natDegree_lt hi.ne_one).mp hi r
    (monic_map_iff.mp hq) hd ((map_dvd_map' _).mp hdv)

private theorem field_of_finite [CharZero F]
    (hc : ∀ z : K, IsAlgebraic F z → z ∈ Set.range (algebraMap F K))
    (E : Type) [Field E] [Algebra F E] [FiniteDimensional F E] :
    IsField (K ⊗[F] E) := by
  let pb := Field.powerBasisOfFiniteOfSeparable F E
  let p := (minpoly F pb.gen).map (algebraMap F K)
  have hpi : Irreducible p :=
    irreducible_map hc (minpoly.monic pb.isIntegral_gen) (minpoly.irreducible pb.isIntegral_gen)
  let i : E →ₐ[F] K ⊗[F] E := includeRight
  have hz : aeval (i pb.gen) p = 0 := by
    dsimp only [p]
    rw [aeval_map_algebraMap, aeval_algHom_apply, minpoly.aeval, map_zero]
  let φ : AdjoinRoot p →ₐ[K] K ⊗[F] E :=
    AdjoinRoot.liftAlgHom p (Algebra.ofId _ _) (i pb.gen) hz
  have hr : φ (AdjoinRoot.root p) = i pb.gen := AdjoinRoot.liftAlgHom_root _ _ _ _
  have hs : Function.Surjective φ := by
    intro x
    induction x with
    | tmul a b =>
      obtain ⟨q, _, hq⟩ := pb.exists_eq_aeval b
      refine ⟨algebraMap K _ a * aeval (AdjoinRoot.root p) (q.map (algebraMap F K)), ?_⟩
      rw [map_mul, φ.commutes, ← aeval_algHom_apply, hr, aeval_map_algebraMap,
        aeval_algHom_apply, ← hq]
      change (a ⊗ₜ[F] (1 : E)) * ((1 : K) ⊗ₜ[F] b) = _
      rw [tmul_mul_tmul, mul_one, one_mul]
    | add a b ha hb =>
      obtain ⟨x,rfl⟩ := ha
      obtain ⟨y,rfl⟩ := hb
      exact ⟨x+y, map_add φ x y⟩
  have hfield := AdjoinRoot.isField_iff_irreducible.mpr hpi
  refine ⟨⟨0,1,zero_ne_one⟩, mul_comm, ?_⟩
  intro x hx
  obtain ⟨y, rfl⟩ := hs x
  obtain ⟨z, hz⟩ := hfield.mul_inv_cancel (show y ≠ 0 from fun e => hx (by rw [e,map_zero]))
  exact ⟨φ z, by rw [← map_mul, hz, map_one]⟩

private theorem specialize_nonzero {A : Type} [CommRing A] [IsDomain A]
    [Algebra F A] [Algebra.FiniteType F A] (a : A) (ha : a ≠ 0) :
    ∃ (P : Ideal A) (_ : P.IsMaximal), a ∉ P := by
  have : IsJacobsonRing A := isJacobsonRing_of_finiteType (A := F)
  by_contra! h
  have mem : a ∈ Ideal.jacobson (⊥ : Ideal A) :=
    Ideal.mem_sInf.mpr fun P hp => h P hp.2
  rw [← Ideal.radical_eq_jacobson, Ideal.isRadical_bot.radical, Ideal.mem_bot] at mem
  exact ha mem

private theorem choose_coefficient {ι : Type} (b : Module.Basis ι F K)
    {A : Type} [CommRing A] [Algebra F A] {x : A ⊗[F] K} (hx : x ≠ 0) :
    ∃ i, (b.baseChange A).repr x i ≠ 0 := by
  by_contra! he
  apply hx
  apply (b.baseChange A).repr.injective
  rw [map_zero]
  exact Finsupp.ext he

private theorem map_coefficient {ι : Type} (b : Module.Basis ι F K)
    {A E : Type} [CommRing A] [CommRing E] [Algebra F A] [Algebra F E]
    (φ : A →ₐ[F] E) (x : A ⊗[F] K) (i : ι) :
    (b.baseChange E).repr (Algebra.TensorProduct.map φ (AlgHom.id F K) x) i =
      φ ((b.baseChange A).repr x i) := by
  induction x with
  | tmul a k =>
    rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, Module.Basis.baseChange_repr_tmul E b,
      Module.Basis.baseChange_repr_tmul A b, map_smul]
  | add x y hx hy =>
    rw [map_add, map_add, Finsupp.add_apply, hx, hy, map_add, Finsupp.add_apply, map_add]

private theorem domain_of_finite_type [CharZero F]
    (hc : ∀ z : K, IsAlgebraic F z → z ∈ Set.range (algebraMap F K))
    (A : Type) [CommRing A] [IsDomain A] [Algebra F A] [Algebra.FiniteType F A] :
    IsDomain (A ⊗[F] K) := by
  let b := Module.Free.chooseBasis F K
  refine (isDomain_iff_noZeroDivisors_and_nontrivial _).mpr ⟨⟨?_⟩, inferInstance⟩
  intro x y hxy
  by_contra! h
  obtain ⟨i, hi⟩ := choose_coefficient b h.1
  obtain ⟨j, hj⟩ := choose_coefficient b h.2
  obtain ⟨P, hP, hn⟩ := specialize_nonzero (F := F) _ (mul_ne_zero hi hj)
  let : Field (A ⧸ P) := Ideal.Quotient.field _
  have := finite_of_finite_type_of_isJacobsonRing F (A ⧸ P)
  let φ := Ideal.Quotient.mkₐ F P
  let ψ := Algebra.TensorProduct.map φ (AlgHom.id F K)
  have hf : IsField ((A ⧸ P) ⊗[F] K) :=
    (Algebra.TensorProduct.comm F (A ⧸ P) K).toMulEquiv.isField (field_of_finite hc _)
  have := hf.isDomain
  have hz : ψ x * ψ y = 0 := by rw [← map_mul, hxy, map_zero]
  apply hn
  apply (Ideal.Quotient.eq_zero_iff_mem).mp
  change φ _ = 0
  rw [map_mul, ← map_coefficient, ← map_coefficient]
  rcases mul_eq_zero.mp hz with hx | hy
  · rw [show Algebra.TensorProduct.map φ (AlgHom.id F K) x = 0 from hx]
    simp
  · rw [show Algebra.TensorProduct.map φ (AlgHom.id F K) y = 0 from hy]
    simp


/-- Every product of two pure-tensor sums lives over a finitely generated
subalgebra of the extended base, where we can specialize at a closed point. -/
theorem domain [CharZero F] (hc : ∀ z : K, IsAlgebraic F z → z ∈ Set.range (algebraMap F K))
    (E : Type) [CommRing E] [IsDomain E] [Algebra F E] :
    IsDomain (E ⊗[F] K) := by
  classical
  refine (isDomain_iff_noZeroDivisors_and_nontrivial _).mpr ⟨⟨?_⟩, inferInstance⟩
  intro x y hxy
  obtain ⟨s, hs⟩ := TensorProduct.exists_finset x
  obtain ⟨t, ht⟩ := TensorProduct.exists_finset y
  let S := (s ∪ t).image Prod.fst
  let A := Algebra.adjoin F (S : Set E)
  have : Algebra.FiniteType F A := .adjoin_of_finite S.finite_toSet
  let ψ := Algebra.TensorProduct.map A.val (AlgHom.id F K)
  have hinj : Function.Injective ψ := Module.Flat.rTensor_preserves_injective_linearMap
    (M := K) A.val.toLinearMap Subtype.val_injective
  have hl (r : Finset (E × K)) (hr : r ⊆ s ∪ t) :
      (∑ p ∈ r, p.1 ⊗ₜ[F] p.2) ∈ ψ.range := by
    apply Subalgebra.sum_mem
    intro p hp
    have hp' : p.1 ∈ A := Algebra.subset_adjoin (Finset.mem_image_of_mem Prod.fst (hr hp))
    exact ⟨(⟨p.1,hp'⟩ : A) ⊗ₜ[F] p.2, rfl⟩
  have hx : x ∈ ψ.range := hs.symm ▸ hl s Finset.subset_union_left
  have hy : y ∈ ψ.range := ht.symm ▸ hl t Finset.subset_union_right
  obtain ⟨x, rfl⟩ := hx
  obtain ⟨y, rfl⟩ := hy
  have := domain_of_finite_type hc A
  change ψ x * ψ y = 0 at hxy
  change ψ x = 0 ∨ ψ y = 0
  have h : x * y = 0 := hinj (by rw [map_mul, hxy, map_zero])
  rcases mul_eq_zero.mp h with he | he
  · exact Or.inl (by rw [he, map_zero])
  · exact Or.inr (by rw [he, map_zero])

theorem field [CharZero F] (hc : ∀ z : K, IsAlgebraic F z → z ∈ Set.range (algebraMap F K))
    (E : Type) [Field E] [Algebra F E] [Algebra.IsAlgebraic F E] :
    IsField (K ⊗[F] E) := by
  have := domain hc E
  exact (Algebra.TensorProduct.comm F K E).toMulEquiv.isField
    (Algebra.TensorProduct.isField_of_isAlgebraic F E K (Or.inl inferInstance))

theorem domain_subring [CharZero F] (hc : ∀ z : K, IsAlgebraic F z → z ∈ Set.range (algebraMap F K))
    {A : Type} [CommRing A] [Algebra F A] (i : A →ₐ[F] K) (hi : Function.Injective i)
    (E : Type) [Field E] [Algebra F E] :
    IsDomain (A ⊗[F] E) := by
  have := domain hc E
  let ψ := Algebra.TensorProduct.map (AlgHom.id F E) i
  have hinj : Function.Injective ψ :=
    Module.Flat.lTensor_preserves_injective_linearMap (M := E) i.toLinearMap hi
  exact Function.Injective.isDomain
    (ψ.comp (Algebra.TensorProduct.comm F A E).toAlgHom) (hinj.comp (AlgEquiv.injective _))


open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem geometric_affine [CharZero F] (hc : ∀ z : K, IsAlgebraic F z → z ∈ Set.range (algebraMap F K))
    {A : Type} [CommRing A] [Algebra F A] (i : A →ₐ[F] K) (hi : Function.Injective i) :
    GeometricallyIntegral (Spec.map (CommRingCat.ofHom (algebraMap F A))) := by
  rw [geometricallyIntegral_iff, geometrically_iff_of_commRing]
  intro E _ _ Y a b h
  have := domain_subring hc i hi E
  exact AlgebraicGeometry.IsIntegral.of_isIso ((pullbackSpecIso F A E).inv ≫ h.isoPullback.inv)

/-- An integral source of a quasi-compact schematically dominant map
forces the target to be integral as well. -/
private theorem integral_image {X Y : Scheme.{0}} (p : X ⟶ Y)
    [IsSchemeTheoreticallyDominant p] [QuasiCompact p] [AlgebraicGeometry.IsIntegral X] :
    AlgebraicGeometry.IsIntegral Y := by
  apply (isIntegral_iff_irreducibleSpace_and_isReduced _).mpr
  refine ⟨(irreducibleSpace_def Y).mpr ?_, IsSchemeTheoreticallyDominant.isReduced p⟩
  have h := ((IrreducibleSpace.isIrreducible_univ X).image p p.continuous.continuousOn).closure
  rw [Set.image_univ, p.denseRange.closure_range] at h
  exact h

/-- A reduced model dominated over the base by the point of the field
extension remains integral after every field extension. -/
theorem geometric_of_dominant [CharZero F]
    (hc : ∀ z : K, IsAlgebraic F z → z ∈ Set.range (algebraMap F K))
    {X : Scheme.{0}} [AlgebraicGeometry.IsReduced X] (π : X ⟶ Spec (.of F))
    (j : Spec (.of K) ⟶ X) [IsDominant j]
    (hj : j ≫ π = Spec.map (CommRingCat.ofHom (algebraMap F K))) :
    GeometricallyIntegral π := by
  have hj' : GeometricallyIntegral (j ≫ π) := by
    rw [hj]
    exact geometric_affine hc (AlgHom.id F K) Function.injective_id
  have : QuasiCompact j := ⟨fun _ _ _ => (Set.toFinite _).isCompact⟩
  have := IsSchemeTheoreticallyDominant.of_isDominant j
  rw [geometricallyIntegral_iff, geometrically_iff_of_commRing]
  intro E _ _ Y a b h
  let e := Spec.map (CommRingCat.ofHom (algebraMap F E))
  have : AlgebraicGeometry.IsIntegral (pullback (j ≫ π) e) :=
    pullback_of_geometrically hj'.geometrically_isIntegral _ _
  have := AlgebraicGeometry.IsIntegral.of_isIso (pullbackRightPullbackFstIso π e j).inv
  have := integral_image (pullback.snd j (pullback.fst π e))
  exact AlgebraicGeometry.IsIntegral.of_isIso h.isoPullback.inv

end BaseChange

open CategoryTheory AlgebraicGeometry

variable {f : Binary}

theorem Primitive.closure (h : Primitive f) (z : K2) (hz : IsAlgebraic (base f) z) :
    z ∈ Set.range (algebraMap (base f) K2) :=
  ⟨⟨z, h z hz⟩, rfl⟩

theorem Primitive.tensor_field (h : Primitive f)
    (E : Type) [Field E] [Algebra (base f) E] [Algebra.IsAlgebraic (base f) E] :
    IsField (K2 ⊗[base f] E) := BaseChange.field h.closure E

theorem Primitive.geometric (h : Primitive f)
    {X : Scheme.{0}} [AlgebraicGeometry.IsReduced X] (π : X ⟶ Spec (.of (base f)))
    (j : Spec (.of K2) ⟶ X) [IsDominant j]
    (hj : j ≫ π = Spec.map (CommRingCat.ofHom (algebraMap (base f) K2))) :
    GeometricallyIntegral π :=
  BaseChange.geometric_of_dominant h.closure π j hj
/-- The coordinate ring generated by the two plane coordinates over the
pencil field inside ℚ(X,Y). -/
def genericAffineRing (f : Binary) : Subalgebra (base f) K2 :=
  Algebra.adjoin (base f) (Set.range fun i : Fin 2 =>
    algebraMap Binary K2 (MvPolynomial.X i))

theorem generic_affine_geometric (hs : Function.Surjective (atPair f)) :
    GeometricallyIntegral
      (Spec.map (CommRingCat.ofHom (algebraMap (base f) (genericAffineRing f)))) :=
  BaseChange.geometric_affine (primitive_of_surjective f hs).closure
    (genericAffineRing f).val Subtype.val_injective

end
end MO21003

#print axioms MO21003.Primitive.tensor_field
#print axioms MO21003.Primitive.geometric
#print axioms MO21003.generic_affine_geometric
