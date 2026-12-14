import Rigidity
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.Algebra.Polynomial.Degree.SmallDegree

/-!
# Ruling out projections of degree one or two

Put K = ℚ(X,Y) and view f as an element of K. Over any coefficient field E
in K containing f, generic rigidity makes every E-endomorphism of K trivial.
A parameter u transcendental over E cannot give a map of degree one or two
to the line. The first case would allow translation of u and the second
would allow conjugation in a quadratic extension.

In particular, a birational chart over ℚ(f) with coordinates u,v satisfying
a quadratic equation in v suffices for a contradiction. The production of
such a chart from a genus assumption is a separate matter. In genus one an
origin over an algebraic closure need not descend to ℚ(f).
-/

open scoped IntermediateField
noncomputable section

namespace MO21003

variable {f : Binary}

open MvPolynomial in
/-- The rational function field has no nonidentity endomorphism fixing f. -/
theorem rigid_endomorphism (hi : Function.Injective (atPair f))
    (σ : PlaneField →+* PlaneField)
    (hσ : σ (algebraMap Binary PlaneField f) = algebraMap Binary PlaneField f) :
    σ = RingHom.id PlaneField := by
  let ι := algebraMap Binary PlaneField
  let φ := σ.comp ι
  have hx : (fun i : Fin 2 => φ (X i)) = ![φ (X 0), φ (X 1)] := by
    funext i
    fin_cases i <;> rfl
  have hc : φ.comp (algebraMap ℚ Binary) = algebraMap ℚ PlaneField := Subsingleton.elim _ _
  have he : MvPolynomial.aeval ![φ (X 0), φ (X 1)] f = ι f := by
    calc
      _ = φ (MvPolynomial.aeval X f) := by
        rw [MvPolynomial.map_aeval, hx, hc]
        rfl
      _ = ι f := by rw [aeval_X_left_apply]; exact hσ
  obtain ⟨h₀, h₁⟩ := Prod.mk.inj (generic_rigidity hi he)
  apply IsFractionRing.injective_comp_algebraMap (A := Binary)
  change φ = ι
  apply MvPolynomial.ringHom_ext
  · intro c
    exact RingHom.congr_fun (Subsingleton.elim (φ.comp C) (ι.comp C)) c
  · intro i
    fin_cases i
    · exact h₀
    · exact h₁

variable {E : Type*} [Field E] [Algebra E PlaneField]

private theorem fixed_by_endomorphism (hi : Function.Injective (atPair f))
    (hf : algebraMap Binary PlaneField f ∈ (algebraMap E PlaneField).range)
    (σ : PlaneField →ₐ[E] PlaneField) (x : PlaneField) : σ x = x := by
  have h : σ (algebraMap Binary PlaneField f) = algebraMap Binary PlaneField f := by
    obtain ⟨a, ha⟩ := hf
    rw [← ha, σ.commutes]
  exact RingHom.congr_fun (rigid_endomorphism hi σ.toRingHom h) x

/-- A finite Galois projection preserving f must have degree one. -/
theorem galois_projection_finrank (hi : Function.Injective (atPair f))
    (hf : algebraMap Binary PlaneField f ∈ (algebraMap E PlaneField).range)
    [FiniteDimensional E PlaneField] [IsGalois E PlaneField] :
    Module.finrank E PlaneField = 1 := by
  rw [← IsGalois.card_aut_eq_finrank]
  apply Nat.card_eq_one_iff_unique.mpr
  refine ⟨⟨fun σ τ => AlgEquiv.ext fun x => ?_⟩, inferInstance⟩
  exact (fixed_by_endomorphism hi hf σ.toAlgHom x).trans
    (fixed_by_endomorphism hi hf τ.toAlgHom x).symm

/-- Quadratic extensions are separable in characteristic zero. -/
theorem no_quadratic_projection [CharZero E] (hi : Function.Injective (atPair f))
    (hf : algebraMap Binary PlaneField f ∈ (algebraMap E PlaneField).range) :
    Module.finrank E PlaneField ≠ 2 := by
  intro hd
  let : Algebra.IsQuadraticExtension E PlaneField := { finrank_eq_two' := hd }
  have he := galois_projection_finrank hi hf
  omega

/-- In the rational case, send u to u+1. -/
theorem no_rational_parameter (hi : Function.Injective (atPair f))
    (hf : algebraMap Binary PlaneField f ∈ (algebraMap E PlaneField).range)
    {u : PlaneField} (hu : Transcendental E u) : E⟮u⟯ ≠ ⊤ := by
  intro hgen
  have hshift : Transcendental E (u + 1) := by
    intro h
    apply hu
    simpa only [add_sub_cancel_right] using h.sub isAlgebraic_one
  let e := (RatFunc.algEquivOfTranscendental u hu).trans
    ((IntermediateField.equivOfEq hgen).trans IntermediateField.topEquiv)
  let g := E⟮u + 1⟯.val.comp (RatFunc.algEquivOfTranscendental (u + 1) hshift).toAlgHom
  have he : e RatFunc.X = u := RatFunc.algEquivOfTranscendental_X u hu
  have hg : g RatFunc.X = u + 1 := RatFunc.algEquivOfTranscendental_X (u + 1) hshift
  have h := fixed_by_endomorphism hi hf (g.comp e.symm.toAlgHom) (e RatFunc.X)
  change g (e.symm (e RatFunc.X)) = e RatFunc.X at h
  rw [e.symm_apply_apply, hg, he] at h
  exact one_ne_zero (add_left_cancel (h.trans (add_zero u).symm))

/-- Every finite projection to a rational parameter has degree at least three. -/
theorem projection_degree_ge_three [CharZero E] (hi : Function.Injective (atPair f))
    (hf : algebraMap Binary PlaneField f ∈ (algebraMap E PlaneField).range)
    {u : PlaneField} (hu : Transcendental E u) (hpos : 0 < Module.finrank E⟮u⟯ PlaneField) :
    3 ≤ Module.finrank E⟮u⟯ PlaneField := by
  have h₁ : Module.finrank E⟮u⟯ PlaneField ≠ 1 :=
    mt IntermediateField.finrank_eq_one_iff_eq_top.mp (no_rational_parameter hi hf hu)
  have hf' : algebraMap Binary PlaneField f ∈ (algebraMap E⟮u⟯ PlaneField).range := by
    obtain ⟨c,hc⟩ := hf
    exact ⟨⟨_, E⟮u⟯.algebraMap_mem c⟩, hc⟩
  have h₂ := no_quadratic_projection hi hf'
  omega

/-- One function cannot account for both independent plane coordinates. -/
theorem transcendental_of_plane_projection (t u : PlaneField)
    (hpos : 0 < Module.finrank (ℚ⟮t⟯)⟮u⟯ PlaneField) : Transcendental ℚ⟮t⟯ u := by
  intro ha
  have := Module.finite_of_finrank_pos hpos
  have := IntermediateField.isAlgebraic_adjoin_simple ha.isIntegral
  have := Algebra.IsAlgebraic.trans ℚ⟮t⟯ (ℚ⟮t⟯)⟮u⟯ PlaneField
  have := IntermediateField.isAlgebraic_adjoin_iff_top.mp this
  have hle := Algebra.IsAlgebraic.trdeg_le_cardinalMk ℚ {t}
  have hge := trdeg_le_of_injective (IsScalarTower.toAlgHom ℚ Binary PlaneField)
    (IsFractionRing.injective Binary PlaneField)
  have h := hge.trans hle
  simp [Binary] at h

local notation "k(" f ")" => ℚ⟮algebraMap Binary PlaneField f⟯

/-- The field ℚ(f,u) generated by the pencil and one other function. -/
abbrev projectionField (f : Binary) (u : PlaneField) :=
  (k(f))⟮u⟯

/-- Every finite projection of the generic fibre to the line has degree at least three. -/
theorem pencil_degree_ge_three (hi : Function.Injective (atPair f)) (u : PlaneField)
    (hpos : 0 < Module.finrank (projectionField f u) PlaneField) :
    3 ≤ Module.finrank (projectionField f u) PlaneField := by
  have hu := transcendental_of_plane_projection (algebraMap Binary PlaneField f) u hpos
  exact projection_degree_ge_three hi
    ⟨⟨_, IntermediateField.mem_adjoin_simple_self _ _⟩, rfl⟩ hu hpos

open Polynomial in
/-- With K = ℚ(f,u,v), no polynomial of degree at most two over ℚ(f,u)
can vanish at v unless it vanishes identically. -/
theorem no_quadratic_chart (hi : Function.Injective (atPair f))
    {u v : PlaneField} (hgen : (k(f))⟮u, v⟯ = ⊤)
    (p : Polynomial (projectionField f u)) (hd : p.natDegree ≤ 2)
    (hroot : aeval v p = 0) : p = 0 := by
  by_contra hp₀
  have hv : IsAlgebraic (projectionField f u) v := ⟨p, hp₀, hroot⟩
  have htop : (projectionField f u)⟮v⟯ = ⊤ := by
    apply IntermediateField.restrictScalars_injective (k(f))
    rw [IntermediateField.restrictScalars_top, projectionField,
      IntermediateField.adjoin_simple_adjoin_simple]
    exact hgen
  have hdeg := IntermediateField.adjoin.finrank hv.isIntegral
  rw [htop, IntermediateField.finrank_top'] at hdeg
  have hl := pencil_degree_ge_three hi u (hdeg.symm ▸ minpoly.natDegree_pos hv.isIntegral)
  have hr := natDegree_le_of_dvd (minpoly.dvd (projectionField f u) v hroot) hp₀
  omega

open Polynomial in
/-- Coefficient form, including linear or constant equations. -/
theorem quadratic_coeffs_zero (hi : Function.Injective (atPair f))
    {u v : PlaneField} (hgen : (k(f))⟮u, v⟯ = ⊤)
    {a b c : PlaneField} (ha : a ∈ projectionField f u)
    (hb : b ∈ projectionField f u) (hc : c ∈ projectionField f u)
    (he : a * v ^ 2 + b * v + c = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  let a' : projectionField f u := ⟨a,ha⟩
  let b' : projectionField f u := ⟨b,hb⟩
  let c' : projectionField f u := ⟨c,hc⟩
  have hp := no_quadratic_chart hi hgen (C a' * X ^ 2 + C b' * X + C c')
    natDegree_quadratic_le (by
      simp only [map_add, map_mul, map_pow, aeval_X, aeval_C]
      exact he)
  have h₁ : a' = 0 := by
    by_contra h
    have hd : (C a' * X ^ 2 + C b' * X + C c').natDegree = 2 := natDegree_quadratic h
    rw [hp, natDegree_zero] at hd
    contradiction
  rw [h₁, map_zero, zero_mul, zero_add] at hp
  have h₂ : b' = 0 := by
    by_contra h
    have hd : (C b' * X + C c').natDegree = 1 := natDegree_linear h
    rw [hp, natDegree_zero] at hd
    contradiction
  rw [h₂, map_zero, zero_mul, zero_add] at hp
  exact ⟨congrArg Subtype.val h₁, congrArg Subtype.val h₂,
    congrArg Subtype.val (C_injective (hp.trans (map_zero C).symm))⟩

/-- No birational plane conic chart over ℚ(f), in any choice of affine coordinates.
The argument also covers degenerate equations. It uses no chosen rational point. -/
theorem conic_coeffs_zero (hi : Function.Injective (atPair f))
    {u v : PlaneField} (hgen : (k(f))⟮u, v⟯ = ⊤)
    {a b c d e g : PlaneField} (ha : a ∈ k(f)) (hb : b ∈ k(f)) (hc : c ∈ k(f))
    (hd : d ∈ k(f)) (he : e ∈ k(f)) (hg : g ∈ k(f))
    (h : a * v ^ 2 + b * u * v + c * u ^ 2 + d * v + e * u + g = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 ∧ g = 0 := by
  have H : ∀ {w x : PlaneField}, x ∈ k(f) → x ∈ projectionField f w :=
    fun {w x} hx => (projectionField f w).algebraMap_mem ⟨x,hx⟩
  have hu : u ∈ projectionField f u := IntermediateField.mem_adjoin_simple_self _ _
  have hgen' : (k(f))⟮v, u⟯ = ⊤ := by rw [Set.pair_comm]; exact hgen
  obtain ⟨ha', hbd, hceg⟩ := quadratic_coeffs_zero hi hgen (H ha)
    (add_mem (mul_mem (H hb) hu) (H hd))
    (add_mem (add_mem (mul_mem (H hc) (pow_mem hu 2)) (mul_mem (H he) hu)) (H hg))
    (by linear_combination h)
  obtain ⟨_, hb', hd'⟩ := quadratic_coeffs_zero hi hgen' (zero_mem _) (H hb) (H hd)
    (by simpa only [zero_mul, zero_add] using hbd)
  obtain ⟨hc', he', hg'⟩ := quadratic_coeffs_zero hi hgen' (H hc) (H he) (H hg) hceg
  exact ⟨ha', hb', hc', hd', he', hg'⟩

/-- The short Weierstrass equation and generation clauses alone give a
contradiction, provided they hold over ℚ(f). These are the corresponding
clauses of OpenAI's `Four.LowGenus.CubicData` at 0a7d702b with a different
coefficient field. Its classification theorem uses algebraic numbers. -/
theorem no_weierstrass_chart (hi : Function.Injective (atPair f))
    {u v : PlaneField} (hgen : (k(f))⟮u, v⟯ = ⊤)
    (a b : k(f)) (h : v ^ 2 = u ^ 3 + (a : PlaneField) * u + (b : PlaneField)) :
    False := by
  have hu : u ∈ projectionField f u := IntermediateField.mem_adjoin_simple_self _ _
  have ha : (a : PlaneField) ∈ projectionField f u := (projectionField f u).algebraMap_mem a
  have hb : (b : PlaneField) ∈ projectionField f u := (projectionField f u).algebraMap_mem b
  have hc := neg_mem (add_mem (add_mem (pow_mem hu 3) (mul_mem ha hu)) hb)
  exact one_ne_zero (quadratic_coeffs_zero hi hgen (one_mem _) (zero_mem _) hc
    (by rw [h, one_mul, zero_mul, add_zero, add_neg_cancel])).1

end MO21003
#print axioms MO21003.conic_coeffs_zero
#print axioms MO21003.no_weierstrass_chart
