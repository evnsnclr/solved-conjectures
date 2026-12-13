import MovingGenericData
import GapMean
import MovingRad

/-!
Apply a fixed ternary system to the variable shifts. The choice of E
depends only on the desired loss in the height coefficient.
-/
namespace Gap364.Moving
open MvPolynomial
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Unbounded
open OAI.NumberTheory.Vojta.Unbounded.LinearForms
open Gap364.Generic (vals frame changeMat base_eq relation prod0 prod1)

theorem generic_frames {deg : ℕ → ℕ → ℕ → ℕ} (forms : UniformFormsBound deg)
    (m : ℕ) (hm : 0 < m) : Generic m := by
  classical
  obtain ⟨_, applyForms⟩ := forms (Fin 3) Bool
  obtain ⟨P,hp,hd,allP⟩ :=
    applyForms (Fin 5) frame false changeMat (4500*m) (by simp; omega)
  obtain ⟨C,bound⟩ := allP 1 (by norm_num)
  refine ⟨_,P,hp,hd,C * cost 1 ℚ,?_⟩
  intro n a b h he
  have hn := h.hn
  have ha := h.ha
  have hb : 0 < b := h.ha.trans h.hab
  have hnz : ∀ i, vals n a b i ≠ 0 := by
    intro i
    obtain ⟨k,hk,hpos,_,_⟩ := entries h i
    rw [hk]
    positivity
  have hX : projectiveHeight (vals n a b) ≤ Real.log ((n+b : ℕ) : ℝ) := by
    apply height_upper (by positivity)
    intro i
    obtain ⟨k,hk,hpos,hsize,_⟩ := entries h i
    exact ⟨k,hk,hpos,hsize⟩
  have hR := rad_upper h hnz (by
    intro i
    obtain ⟨k,hk,_,_,hdvd⟩ := entries h i
    exact ⟨k,hk,hdvd⟩)
  have hbase : aeval (vals n a b ∘ frame false) P ≠ 0 := by
    rw [base_eq, aeval_eq_eval]
    exact he
  let s : Place ℚ → Bool := fun v => if v.IsInf then false else true
  have lo := frame_lower (vals n a b) hnz (fun v => frame (s v))
    (n*a*b) 1 (n*(n+a)*(n+b))
    (by positivity) (by norm_num) (by positivity)
    (by
      intro v hv
      simp only [s, ite_eq_left hv]
      exact prod0 n a b)
    (by
      intro v hv
      simp only [s, ite_eq_right hv, prod1, Nat.cast_one, map_one, mul_one]
      exact le_rfl)
  have up := bound ℚ (vals n a b) hbase hnz (relation n a b) s
  rw [factor_eq m hm] at up
  norm_num only [Fintype.card_fin, Nat.cast_ofNat] at lo
  apply numeric hm h _ up hX hR
  simpa only [Nat.cast_one] using lo

end Gap364.Moving
#print axioms Gap364.Moving.generic_frames
