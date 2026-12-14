import VolumeBridge
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Generic volume on a surface as a biderivation

Compute in the generic basis supplied by OpenAI's volume comparison.
The second input is fixed when differentiating in the first.
-/

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Transcendence.LineBundle
open KaehlerDifferential

noncomputable section
namespace MO21003

variable {k : Type} [Field k] {Y : Scheme.{0}} [IsIntegral Y] {π : Y ⟶ Sp k}
  (h : SmoothN π 2)

private theorem volume_pair_formula :
    letI := π.spFn.toAlgebra
    ∃ (D₀ D₁ : Derivation k Y.Fn Y.Fn) (c : Y.Fn),
      ∀ u v : Y.Fn, h.genericVolume ![u,v] = c * (D₀ u * D₁ v - D₀ v * D₁ u) := by
  let := π.spFn.toAlgebra
  obtain ⟨b,c,_,hb⟩ := h.genericVolume_det
  let δ := KaehlerDifferential.D k Y.Fn
  refine ⟨(b.coord 0).compDer δ, (b.coord 1).compDer δ, c, ?_⟩
  intro u v
  rw [hb, Module.Basis.det_apply, Matrix.det_fin_two]
  rfl

/-- The scalar of du ∧ dv is a k-derivation in u for any fixed v. -/
theorem volume_derivation (v : Y.Fn) :
    letI := π.spFn.toAlgebra
    ∃ D : Derivation k Y.Fn Y.Fn, ∀ u : Y.Fn, D u = h.genericVolume ![u,v] := by
  let := π.spFn.toAlgebra
  obtain ⟨D₀,D₁,c,he⟩ := volume_pair_formula h
  refine ⟨(c * D₁ v) • D₀ - (c * D₀ v) • D₁, ?_⟩
  intro u
  rw [he, Derivation.sub_apply, Derivation.smul_apply, Derivation.smul_apply,
    smul_eq_mul, smul_eq_mul]
  ring

theorem volume_swap (u v : Y.Fn) :
    h.genericVolume ![u,v] = -h.genericVolume ![v,u] := by
  let := π.spFn.toAlgebra
  obtain ⟨_,_,_,he⟩ := volume_pair_formula h
  rw [he, he]
  ring

theorem volume_self (u : Y.Fn) : h.genericVolume ![u,u] = 0 := by
  let := π.spFn.toAlgebra
  obtain ⟨_,_,_,he⟩ := volume_pair_formula h
  rw [he, sub_self, mul_zero]

/-- Local functions times the wedge of two local differentials are regular. -/
theorem regular_volume_pair {p : Y} {g u v : Y.Fn} (hg : g ∈ Y.fnLocal p)
    (hu : u ∈ Y.fnLocal p) (hv : v ∈ Y.fnLocal p) :
    (canonical π).Regular p (g * h.genericVolume ![u,v]) := by
  obtain ⟨u,rfl⟩ := hu
  obtain ⟨v,rfl⟩ := hv
  have he : ![Y.toFn p u,Y.toFn p v] = Y.toFn p ∘ ![u,v] := by
    funext i
    fin_cases i <;> rfl
  rw [Regular, mul_left_comm, he, coeff_volume_toFn]
  exact mul_mem hg (Y.toFn_mem ..)

open MvPolynomial

variable {F : Type*} [Field F] [Algebra k F]

theorem deriv_aeval_pair (δ : Derivation k F F) (x y : F)
    (f : MvPolynomial (Fin 2) k) :
    δ (aeval ![x,y] f) = aeval ![x,y] (pderiv 0 f) * δ x +
      aeval ![x,y] (pderiv 1 f) * δ y := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg =>
    rw [map_add, map_add, hf, hg, map_add (pderiv 0), map_add (pderiv 1), map_add, map_add]
    ring
  | mul_X f i hf =>
    rw [map_mul, δ.leibniz, hf, (pderiv 0).leibniz, (pderiv 1).leibniz]
    fin_cases i <;> simp [smul_eq_mul] <;> ring

/-- Polynomial value in two regular functions. -/
def planeEval (π : Y ⟶ Sp k) (x y : Y.Fn) : MvPolynomial (Fin 2) k →+* Y.Fn :=
  letI := π.spFn.toAlgebra
  (aeval ![x,y]).toRingHom

theorem planeEval_mem {p : Y} {x y : Y.Fn} (hx : x ∈ Y.fnLocal p)
    (hy : y ∈ Y.fnLocal p) (f : MvPolynomial (Fin 2) k) :
    planeEval π x y f ∈ Y.fnLocal p := by
  let := π.spFn.toAlgebra
  change aeval ![x,y] f ∈ Y.fnLocal p
  induction f using MvPolynomial.induction_on with
  | C a => rw [aeval_C]; exact π.spFn_mem p a
  | add f g hf hg => rw [map_add]; exact add_mem hf hg
  | mul_X f i hf =>
    rw [map_mul, aeval_X]
    apply mul_mem hf
    fin_cases i
    · exact hx
    · exact hy

theorem volume_planeEval (x y v : Y.Fn) (f : MvPolynomial (Fin 2) k) :
    h.genericVolume ![planeEval π x y f,v] =
      planeEval π x y (pderiv 0 f) * h.genericVolume ![x,v] +
      planeEval π x y (pderiv 1 f) * h.genericVolume ![y,v] := by
  let := π.spFn.toAlgebra
  obtain ⟨D,hD⟩ := volume_derivation h v
  rw [← hD, ← hD, ← hD]
  exact deriv_aeval_pair D x y f

end MO21003

#print axioms MO21003.volume_derivation
#print axioms MO21003.volume_planeEval
