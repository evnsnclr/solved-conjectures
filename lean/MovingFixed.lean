import MovingBase
import GapMean
import MovingRad
import OAI.NumberTheory.Vojta.Unbounded.LinearForms.UniformBound
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Ring.IsNonarchimedean

/-!
The fixed-slope estimate for the moving quartic with any positive integer shifts.
A fixed slope allows three integral shears, whose coefficients are fixed
before applying the uniform linear forms inequality. We choose a frame
separately at each finite place. No coprimality hypothesis is needed.
-/
namespace Gap364.Moving

open MvPolynomial
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Unbounded
open OAI.NumberTheory.Vojta.Unbounded.LinearForms

noncomputable section

private def ffA (n t a b : ℕ) : Fin 4 → ℚ :=
  ![(n : ℚ), (t : ℚ), ((n+a : ℕ) : ℚ), ((n+b : ℕ) : ℚ)]

private def ffIdx : Fin 3 → Fin 2 → Fin 4 :=
  ![![0, 1], ![2, 1], ![3, 1]]

private def ffShear (k : ℕ) : (Matrix (Fin 2) (Fin 2) ℤ)ˣ :=
  ⟨!![1, -(k : ℤ); 0, 1], !![1, (k : ℤ); 0, 1],
   by simp [Matrix.one_fin_two],
   by simp [Matrix.one_fin_two]⟩

private def ffM (r m : ℕ) : Fin 3 → (Matrix (Fin 2) (Fin 2) ℤ)ˣ :=
  ![ffShear 0, ffShear r, ffShear m]

private theorem ff_relation (n t r m : ℕ) (j : Fin 3) :
    ((ffM r m j).val.map (Int.castRingHom ℚ)).mulVec
        (ffA n t (r*t) (m*t) ∘ ffIdx j) =
      ffA n t (r*t) (m*t) ∘ ffIdx 0 := by
  funext i
  fin_cases j <;> fin_cases i <;>
    simp [ffM, ffShear, ffA, ffIdx, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- One endpoint's norm times the product of the norms of the three
differences is no larger than the product of the endpoint norms. -/
private theorem ff_min {x y z a b c : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (a1 : a ≤ 1) (b1 : b ≤ 1) (c1 : c ≤ 1)
    (aa : a ≤ max x y) (bb : b ≤ max x z) (cc : c ≤ max y z) :
    x * (a*b*c) ≤ x*y*z ∨ y * (a*b*c) ≤ x*y*z ∨ z * (a*b*c) ≤ x*y*z := by
  have one (u v w i j k : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v)
      (hj : 0 ≤ j) (hk : 0 ≤ k)
      (hiv : i ≤ v) (hjw : j ≤ w) (hk1 : k ≤ 1) :
      u * (i*j*k) ≤ u*v*w := by
    calc
      u * (i*j*k) ≤ u*(v*w*1) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul (mul_le_mul hiv hjw hj hv) hk1 hk
            (mul_nonneg hv (hj.trans hjw))) hu
      _ = u*v*w := by ring
  have first (hxy : x ≤ y) (hxz : x ≤ z) : x * (a*b*c) ≤ x*y*z := by
    exact one x y z a b c hx hy hb hc (aa.trans (max_le hxy le_rfl))
      (bb.trans (max_le hxz le_rfl)) c1
  have second (hyx : y ≤ x) (hyz : y ≤ z) : y * (a*b*c) ≤ x*y*z := by
    calc
      y * (a*b*c) = y * (a*c*b) := by ring
      _ ≤ y*x*z := one y x z a c b hy hx hc hb
        (aa.trans (max_le le_rfl hyx)) (cc.trans (max_le hyz le_rfl)) b1
      _ = x*y*z := by ring
  have third (hzx : z ≤ x) (hzy : z ≤ y) : z * (a*b*c) ≤ x*y*z := by
    calc
      z * (a*b*c) = z * (b*c*a) := by ring
      _ ≤ z*x*y := one z x y b c a hz hx hc ha
        (bb.trans (max_le le_rfl hzx)) (cc.trans (max_le le_rfl hzy)) a1
      _ = x*y*z := by ring
  rcases le_total x y with hxy | hyx
  · rcases le_total x z with hxz | hzx
    · exact .inl (first hxy hxz)
    · exact .inr (.inr (third hzx (hzx.trans hxy)))
  · rcases le_total y z with hyz | hzy
    · exact .inr (.inl (second hyx hyz))
    · exact .inr (.inr (third (hzy.trans hyx) hzy))

private theorem ff_finite (v : Place ℚ) (hv : ¬v.IsInf) (n t a b : ℕ) (hab : a < b) :
    ∃ j : Fin 3, v.abv (∏ i, ffA n t a b (ffIdx j i)) *
      v.abv ((a*b*(b-a) : ℕ) : ℚ) ≤ v.abv ((t*n*(n+a)*(n+b) : ℕ) : ℚ) := by
  have ultra := v.isNonarchimedean hv
  have small (k : ℕ) : v.abv (k : ℚ) ≤ 1 :=
    ultra.apply_natCast_le_one (by simp) (map_one v.abv)
  have diff (x y d : ℕ) (he : x+d=y) :
      v.abv (d : ℚ) ≤ max (v.abv (x : ℚ)) (v.abv (y : ℚ)) := by
    have e : (d : ℚ) = -(x : ℚ) + (y : ℚ) := by
      rw [← he, Nat.cast_add]
      ring
    rw [e]
    exact (ultra _ _).trans (max_le_max (le_of_eq (v.abv.map_neg _)) le_rfl)
  have finish (u : ℕ) (h : v.abv (u : ℚ) *
      (v.abv (a : ℚ) * v.abv (b : ℚ) * v.abv ((b-a : ℕ) : ℚ)) ≤
      v.abv (n : ℚ) * v.abv ((n+a : ℕ) : ℚ) * v.abv ((n+b : ℕ) : ℚ)) :
      v.abv ((u : ℚ) * (t : ℚ)) * v.abv ((a*b*(b-a) : ℕ) : ℚ) ≤
        v.abv ((t*n*(n+a)*(n+b) : ℕ) : ℚ) := by
    simp only [Nat.cast_mul, map_mul]
    convert mul_le_mul_of_nonneg_left h (v.abv.nonneg (t : ℚ)) using 1 <;> ring
  rcases ff_min (v.abv.nonneg (n : ℚ)) (v.abv.nonneg ((n+a : ℕ) : ℚ))
      (v.abv.nonneg ((n+b : ℕ) : ℚ)) (v.abv.nonneg (a : ℚ))
      (v.abv.nonneg (b : ℚ)) (v.abv.nonneg ((b-a : ℕ) : ℚ))
      (small a) (small b) (small (b-a)) (diff n (n+a) a rfl) (diff n (n+b) b rfl)
      (diff (n+a) (n+b) (b-a) (by omega)) with h | h | h
  · refine ⟨0, ?_⟩
    rw [Fin.prod_univ_two]
    exact finish n h
  · refine ⟨1, ?_⟩
    rw [Fin.prod_univ_two]
    exact finish (n+a) h
  · refine ⟨2, ?_⟩
    rw [Fin.prod_univ_two]
    exact finish (n+b) h

private theorem ff_select (n t a b : ℕ) (hab : a < b) :
    ∃ s : Place ℚ → Fin 3,
      (∀ v : Place ℚ, v.IsInf →
        ∏ i, ffA n t a b (ffIdx (s v) i) = ((n*t : ℕ) : ℚ)) ∧
      (∀ v : Place ℚ, ¬v.IsInf → v.abv (∏ i, ffA n t a b (ffIdx (s v) i)) *
        v.abv ((a*b*(b-a) : ℕ) : ℚ) ≤ v.abv ((t*n*(n+a)*(n+b) : ℕ) : ℚ)) := by
  classical
  let s : Place ℚ → Fin 3 := fun v =>
    if h : v.IsInf then 0 else (ff_finite v h n t a b hab).choose
  refine ⟨s, ?_, ?_⟩
  · intro v hv
    simp only [s, dite_eq_left hv, Fin.prod_univ_two, Nat.cast_mul]
    rfl
  · intro v hv
    simp only [s, dite_eq_right hv]
    exact (ff_finite v hv n t a b hab).choose_spec

private theorem ff_numeric {m n t a b : ℕ} (hm : 0 < m) (h : SmallGap n a b) (ht : 0 < t)
    {X Y Z C : ℝ}
    (lo : 2*X + Real.log ((t*n*(n+a)*(n+b) : ℕ) : ℝ) -
      Real.log ((a*b*(b-a) : ℕ) : ℝ) - Real.log ((n*t : ℕ) : ℝ) ≤ Y)
    (up : Y ≤ (2+1/(m : ℝ))*X + Z + C)
    (hX : X ≤ Real.log ((n+b : ℕ) : ℝ))
    (hZ : Z ≤ Quartic.count (n*(n+a)*(n+b)) + 2*Real.log b) :
    excess m n a b ≤ 6*Real.log b + C := by
  have hn := h.hn
  have ha := h.ha
  have hb := h.hb
  have hab := h.hab
  have hba : 0 < b-a := Nat.sub_pos_of_lt hab
  have hbn := h.hbn
  have mono (u v : ℕ) (hu : 0 < u) (huv : u ≤ v) :
      Real.log u ≤ Real.log v :=
    Real.log_le_log (by positivity) (by exact_mod_cast huv)
  have upper : Real.log ((n+b : ℕ) : ℝ) ≤ Real.log n + Real.log 2 := by
    rw [← Real.log_mul (by positivity) (by norm_num)]
    refine Real.log_le_log (by positivity) ?_
    exact_mod_cast (show n+b ≤ n*2 by omega)
  have fle : 1 / (m : ℝ) ≤ 1 := by
    rw [div_le_iff₀ (by positivity), one_mul]
    exact_mod_cast (Nat.succ_le_of_lt hm)
  have log2 : Real.log 2 ≤ Real.log b :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hb)
  have loss : 1 / (m : ℝ) * X ≤ 1 / (m : ℝ) * Real.log n + Real.log b := by
    have aux := mul_le_mul_of_nonneg_left (hX.trans upper)
      (show 0 ≤ 1 / (m : ℝ) by positivity)
    rw [mul_add] at aux
    have h2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    exact aux.trans (add_le_add le_rfl ((mul_le_of_le_one_left h2 fle).trans log2))
  simp only [Nat.cast_mul] at lo
  repeat rw [Real.log_mul (by positivity) (by positivity)] at lo
  unfold excess
  linarith only [lo, up, hZ, loss, mono n (n+a) hn (by omega),
    mono n (n+b) hn (by omega), mono a b ha hab.le, mono (b-a) b hba (by omega)]

private theorem ff_input (n t a b : ℕ) (h : SmallGap n a b) (ht : 0 < t) (hta : t ≤ a)
    (htd : t ∣ a) :
    (∀ i, ffA n t a b i ≠ 0) ∧
    projectiveHeight (ffA n t a b) ≤ Real.log ((n+b : ℕ) : ℝ) ∧
    radical (ffA n t a b) ≤ Quartic.count (n*(n+a)*(n+b)) + 2*Real.log b := by
  have hn := h.hn
  have hab := h.hab
  have ha : ∀ i, ffA n t a b i ≠ 0 := by
    intro i
    fin_cases i
    · change (n : ℚ) ≠ 0
      positivity
    · change (t : ℚ) ≠ 0
      positivity
    · change ((n+a : ℕ) : ℚ) ≠ 0
      positivity
    · change ((n+b : ℕ) : ℚ) ≠ 0
      positivity
  refine ⟨ha, height_upper (N := n+b) (by omega) ?_, rad_upper h ha ?_⟩
  · intro i
    fin_cases i
    · exact ⟨n, rfl, hn, by omega⟩
    · exact ⟨t, rfl, ht, by omega⟩
    · exact ⟨n+a, rfl, by omega, by omega⟩
    · exact ⟨n+b, rfl, by omega, le_rfl⟩
  · intro i
    fin_cases i
    · refine ⟨n, rfl, (n+a)*(n+b)*a*b, ?_⟩
      ring
    · refine ⟨t, rfl, htd.trans ?_⟩
      exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    · refine ⟨n+a, rfl, n*(n+b)*a*b, ?_⟩
      ring
    · refine ⟨n+b, rfl, n*(n+a)*a*b, ?_⟩
      ring

/-- A fixed rational direction gives an estimate with no powerfulness hypothesis.
The constant and exceptional polynomial may depend on the direction and m. -/
theorem fixed_frames {deg : ℕ → ℕ → ℕ → ℕ} (forms : UniformFormsBound deg)
    (m : ℕ) (hm : 0 < m) : Slopes m := by
  intro r s hr hrs
  obtain ⟨_, applyForms⟩ := forms (Fin 2) (Fin 3)
  obtain ⟨P, hp, hd, allP⟩ := applyForms (Fin 4) ffIdx 0 (ffM r s) (1600*m)
    (by simp only [Fintype.card_fin]; omega)
  obtain ⟨C, bound⟩ := allP 1 (by norm_num)
  refine ⟨_, P, hp, hd, C * cost 1 ℚ, ?_⟩
  intro n t h hP
  have ht : 0 < t := by
    have ha := h.ha
    by_contra ht0
    have : t = 0 := by omega
    simp [this] at ha
  have hta : t ≤ r*t := Nat.le_mul_of_pos_left _ hr
  obtain ⟨ha, hX, hZ⟩ := ff_input n t (r*t) (s*t) h ht hta (dvd_mul_left _ _)
  obtain ⟨sel, si, sf⟩ := ff_select n t (r*t) (s*t) h.hab
  have hx : ffA n t (r*t) (s*t) ∘ ffIdx 0 = ![(n : ℚ), (t : ℚ)] := by
    funext i
    fin_cases i <;> rfl
  have hp' : MvPolynomial.aeval (ffA n t (r*t) (s*t) ∘ ffIdx 0) P ≠ 0 := by
    rw [hx, MvPolynomial.aeval_eq_eval]
    exact hP
  have hn := h.hn
  have hba := Nat.sub_pos_of_lt h.hab
  have hs : 0 < s := hr.trans hrs
  have lo := frame_lower (ffA n t (r*t) (s*t)) ha (fun v => ffIdx (sel v))
    (n*t) (r*t*(s*t)*(s*t-r*t)) (t*n*(n+r*t)*(n+s*t))
    (by positivity) (by positivity) (by positivity) si sf
  have up := bound ℚ (ffA n t (r*t) (s*t)) hp' ha (ff_relation n t r s) sel
  norm_num only [Fintype.card_fin, Nat.cast_ofNat] at lo
  have hfac : factor (Fin 2) (Fin 4) (1600*m) = 2+1/(m : ℝ) := by
    norm_num [factor]
    field_simp
  rw [hfac] at up
  exact ff_numeric hm h ht lo up hX hZ

end
end Gap364.Moving

#print axioms Gap364.Moving.fixed_frames
