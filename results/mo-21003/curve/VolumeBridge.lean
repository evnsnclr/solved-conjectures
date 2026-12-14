import OAI.NumberTheory.Vojta.Geometry.Logarithmic.LocalFormula
import OAI.NumberTheory.Vojta.Geometry.LineBundle.SectionOperations
import OAI.NumberTheory.Transcendence.Fields.Kaehler
import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Local determinant test for regularity of a rational top form

Use the canonical line and local volume comparison of OpenAI/math
0a7d702ba75db81ba09de7600adeefcd637588c1. The chart at a stalk gives
a basis of differentials at the generic point. Its determinant tests
regularity in a single scalar valuation inequality.
-/

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Transcendence.LineBundle
open KaehlerDifferential

noncomputable section
namespace MO21003

variable {k : Type} [Field k] {Y : Scheme.{0}} [IsIntegral Y] {π : Y ⟶ Sp k} {n : ℕ}

theorem smoothN_of_dim (π : Y ⟶ Sp k) [Smooth π]
    (hd : topologicalKrullDim Y = (n : WithBot ℕ∞)) : SmoothN π n := by
  refine ⟨inferInstance, fun y => ?_⟩
  exact_mod_cast (π.rdim_eq_dim y).trans hd

/-- Algebraically independent coordinates give a nonzero rational top form. -/
theorem genericVolume_ne_zero [CharZero k] (h : SmoothN π n) {z : Fin n → Y.Fn}
    (hz : letI := π.spFn.toAlgebra; AlgebraicIndependent k z) : h.genericVolume z ≠ 0 := by
  let := π.spFn.toAlgebra
  have := charZero_of_injective_algebraMap (algebraMap k Y.Fn).injective
  obtain ⟨b,c,hc,hb⟩ := h.genericVolume_det
  have hi := Fields.ai_iff_li_differential.mp hz
  have := Module.Finite.of_basis b
  rw [hb]
  exact mul_ne_zero hc.ne_zero (b.is_basis_iff_det.mp
    ⟨hi,hi.span_eq_top_of_card_eq_finrank' (Module.finrank_eq_card_basis b).symm⟩).ne_zero

variable {x : Y} {u : Fin n → Y.Os x}

/-- A tuple of stalk elements gives an actual regular section locally. -/
theorem coeff_volume_toFn (h : SmoothN π n) (x : Y) (u : Fin n → Y.Os x) :
    (canonical π).coeff x * h.genericVolume (Y.toFn x ∘ u) = Y.toFn x (h.volume x u) := by
  choose r hr he using fun i => Y.exists_regAt (u i)
  let v : Y.Raw := fun y => h.volume y (fun i => r i y)
  have hv : (canonical π).RegAt x v :=
    h.cot.regAt_volume fun i => cotangent.regAt_dx π (hr i)
  have hu : (Y.toFn x ∘ u) = fun i => r i (genericPoint Y) :=
    funext fun i => by rw [Function.comp_apply, ← he i]; exact (hr i).toFn
  have he' : v x = h.volume x u := congrArg (h.volume x) (funext he)
  rw [hu, ← he']
  exact hv.toFn.symm

/-- The determinant of dz written in the generic basis du of the local chart. -/
def chartJacobian (hc : π.Chart x u) (z : Fin n → Y.Fn) : Y.Fn :=
  letI := π.spFn.toAlgebra
  let h : (algebraMap k Y.Fn).FormalChart (Y.toFn x ∘ u) := chart_formal_atGen hc
  h.basis.det (KaehlerDifferential.D k Y.Fn ∘ z)

theorem genericVolume_chart (h : SmoothN π n) (hc : π.Chart x u) (z : Fin n → Y.Fn) :
    h.genericVolume z = h.genericVolume (Y.toFn x ∘ u) * chartJacobian hc z := by
  let := π.spFn.toAlgebra
  have hu : (algebraMap k Y.Fn).FormalChart (Y.toFn x ∘ u) := chart_formal_atGen hc
  obtain ⟨b,c,_,hb⟩ := h.genericVolume_det
  have he : ⇑hu.basis = KaehlerDifferential.D k Y.Fn ∘ (Y.toFn x ∘ u) :=
    funext hu.basis_apply
  rw [hb, hb, ← he, mul_assoc]
  exact congrArg (c * ·) (DFunLike.congr_fun
    (AlternatingMap.eq_smul_basis_det hu.basis b.det) (KaehlerDifferential.D k Y.Fn ∘ z))

/-- Scalar membership is equivalent to regularity of the corresponding
multiple of the rational form, at any point admitting the given chart. -/
theorem regular_genericVolume_iff_mem (h : SmoothN π n) (hc : π.Chart x u)
    (g : Y.Fn) (z : Fin n → Y.Fn) :
    (canonical π).Regular x (g * h.genericVolume z) ↔
      g * chartJacobian hc z ∈ Y.fnLocal x := by
  have he : (canonical π).coeff x * (g * h.genericVolume z) =
      Y.toFn x (h.volume x u) * (g * chartJacobian hc z) := by
    rw [genericVolume_chart h hc, ← coeff_volume_toFn h x u]
    ac_rfl
  rw [Regular, he]
  refine ⟨fun hm => ?_, fun hm => mul_mem (Y.toFn_mem ..) hm⟩
  have hu := h.volume_chart hc
  have hz := (hu.map (Y.toFn x)).ne_zero
  have hin := mul_mem (Y.toFn_inv_mem hu) hm
  rwa [inv_mul_cancel_left₀ hz] at hin

local instance (x : Y) : IsDomain (Y.Os x) :=
  inferInstanceAs (IsDomain (Y.presheaf.stalk x))

/-- The valuation subring of the function field supplied by a DVR stalk. -/
def stalkValuation (x : Y) [IsDiscreteValuationRing (Y.Os x)] : ValuationSubring Y.Fn :=
  ⟨Y.fnLocal x, fun z => ValuationRing.isInteger_or_isInteger (Y.Os x) z⟩

/-- The multiplicative valuation is at most one precisely when the form
is regular at the indicated prime divisor. -/
theorem regular_genericVolume_iff [IsDiscreteValuationRing (Y.Os x)]
    (h : SmoothN π n) (hc : π.Chart x u) (g : Y.Fn) (z : Fin n → Y.Fn) :
    (canonical π).Regular x (g * h.genericVolume z) ↔
      (stalkValuation x).valuation (g * chartJacobian hc z) ≤ 1 := by
  rw [regular_genericVolume_iff_mem h hc, ValuationSubring.valuation_le_one_iff]
  rfl

end MO21003

#print axioms MO21003.genericVolume_ne_zero
#print axioms MO21003.regular_genericVolume_iff
