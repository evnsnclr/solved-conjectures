import AxWeight
import Mathlib.Tactic.Ring

namespace TarskiAx
noncomputable section
variable {C K Γ : Type} [Field C] [Field K] [Algebra C K]
  [LinearOrderedCommGroupWithZero Γ] {v : Valuation K Γ}

lemma vpos {x : K} (v : Valuation K Γ) (hx : x ≠ 0) : 0 < v x :=
  pos_of_ne_zero ((map_ne_zero v).mpr hx)

lemma vne {x : K} (v : Valuation K Γ) (hx : v x ≠ 0) : x ≠ 0 :=
  (map_ne_zero v).mp hx

lemma Scale.nat [CharZero C] (H : Scale C v) (n : ℕ) (hn : n ≠ 0) :
    v (n : K) = 1 := by
  simpa using H.unit (n : C) (Nat.cast_ne_zero.mpr hn)

lemma Scale.int_le (H : Scale C v) (n : ℤ) : v (n : K) ≤ 1 := by
  by_cases h : (n : C) = 0
  · have ht : (n : K) = 0 := by simpa using congrArg (algebraMap C K) h
    rw [ht, map_zero]; exact zero_le
  simpa using (H.unit (n : C) h).le

lemma Weight.le (χ : Weight v) (x : K) : v (χ.w x) ≤ 1 := by
  rcases eq_or_ne (χ.w x) 0 with h|h
  · rw [h,map_zero]; exact zero_le
  exact (χ.unit h).le

lemma Weight.one (χ : Weight v) : χ.w 1 = 0 := by
  simpa using χ.mul one_ne_zero one_ne_zero

lemma Weight.of_unit (χ : Weight v) {x : K} (h : v x = 1) : χ.w x = 0 :=
  (χ.same (h.trans v.map_one.symm)).trans χ.one

lemma Weight.pow (χ : Weight v) {x : K} (hx : x ≠ 0) (n : ℕ) :
    χ.w (x^n) = n * χ.w x := by
  induction n with
  | zero => simp [χ.one]
  | succ n ih => rw [pow_succ, χ.mul (pow_ne_zero n hx) hx, ih, Nat.cast_succ, add_mul, one_mul]

/-- The Euler leading-term prescription on a single nonzero field element. -/
def Good (χ : Weight v) (d : Derivation C K K) (x : K) : Prop :=
  x ≠ 0 → v (d x - χ.w x * x) < v x

/-- A new derivation may be chosen for each finite request. -/
def Approx (C : Type) [Field C] [Algebra C K] (χ : Weight v) : Prop :=
  ∀ S : Finset K, ∃ d : Derivation C K K, ∀ x ∈ S, Good χ d x

variable {χ : Weight v} {d : Derivation C K K} {x y : K}

lemma Good.zero : Good χ d 0 := fun h => (h rfl).elim

lemma Good.one : Good χ d 1 := by
  intro _
  simp [χ.one]

lemma Good.constant (H : Scale C v) (a : C) : Good χ d (algebraMap C K a) := by
  intro h
  have hv := H.unit a (fun ha => h (by rw [ha,map_zero]))
  rw [d.map_algebraMap, χ.of_unit hv, zero_mul, sub_zero, map_zero, hv]
  exact zero_lt_one

lemma Good.bound (h : Good χ d x) : v (d x) ≤ v x := by
  rcases eq_or_ne x 0 with rfl|hx
  · simp
  have b : v (χ.w x * x) ≤ v x := by
    rw [map_mul]; simpa using mul_le_mul_of_nonneg_right (χ.le x) (show 0 ≤ v x from zero_le)
  rw [← sub_add_cancel (d x) (χ.w x * x)]
  exact v.map_add_le (h hx).le b

lemma Good.err_le (h : Good χ d x) (a : K) : v (d x - χ.w a * x) ≤ v x := by
  apply v.map_sub_le h.bound
  rw [map_mul]
  simpa using mul_le_mul_of_nonneg_right (χ.le a) (show 0 ≤ v x from zero_le)

lemma Good.err_lt (h : Good χ d x) (hy : y ≠ 0) (hxy : v x ≤ v y) :
    v (d x - χ.w y * x) < v y := by
  rcases hxy.eq_or_lt with hxy|hxy
  · rw [← χ.same hxy, ← hxy]
    exact h (vne v (hxy.trans_ne (vpos v hy).ne'))
  exact (h.err_le y).trans_lt hxy

lemma Good.add (h : Good χ d x) (h' : Good χ d y)
    (hn : v (x+y) = max (v x) (v y)) : Good χ d (x+y) := by
  intro hne
  rw [map_add,mul_add, add_sub_add_comm]
  exact v.map_add_lt (h.err_lt hne (by rw [hn]; exact le_max_left ..))
    (h'.err_lt hne (by rw [hn]; exact le_max_right ..))

lemma Good.mul (h : Good χ d x) (h' : Good χ d y) : Good χ d (x*y) := by
  intro hne
  obtain ⟨hx,hy⟩ := mul_ne_zero_iff.mp hne
  rw [d.leibniz, smul_eq_mul, smul_eq_mul, χ.mul hx hy, map_mul]
  rw [show x * d y + y * d x - (χ.w x + χ.w y) * (x*y) =
    x * (d y - χ.w y * y) + y * (d x - χ.w x * x) by ring]
  apply v.map_add_lt
  · rw [map_mul]; exact mul_lt_mul_of_pos_left (h' hy) (vpos v hx)
  · rw [map_mul, mul_comm (v x)]; exact mul_lt_mul_of_pos_left (h hx) (vpos v hy)

lemma Good.pow (h : Good χ d x) (n : ℕ) : Good χ d (x^n) := by
  induction n with
  | zero => rw [pow_zero]; exact .one
  | succ n ih => rw [pow_succ]; exact ih.mul h

lemma Good.cancel (hxy : Good χ d (x*y)) (h : Good χ d x) (hx : x ≠ 0) :
    Good χ d y := by
  intro hy
  have hs := hxy (mul_ne_zero hx hy)
  rw [d.leibniz, smul_eq_mul, smul_eq_mul, χ.mul hx hy, map_mul] at hs
  apply lt_of_mul_lt_mul_left _ (a := v x) zero_le
  rw [← map_mul]
  rw [show x * (d y - χ.w y * y) =
    (x * d y + y * d x - (χ.w x + χ.w y) * (x*y)) - y * (d x - χ.w x * x) by ring]
  apply v.map_sub_lt hs
  rw [map_mul,mul_comm (v x)]; exact mul_lt_mul_of_pos_left (h hx) (vpos v hy)

lemma Good.inv (h : Good χ d x) : Good χ d x⁻¹ := by
  rcases eq_or_ne x 0 with rfl|hx
  · rw [inv_zero]; exact .zero
  exact Good.cancel (by rw [mul_inv_cancel₀ hx]; exact .one) h hx

lemma Good.div (h : Good χ d x) (h' : Good χ d y) : Good χ d (x/y) := by
  rw [div_eq_mul_inv]; exact h.mul h'.inv

lemma Good.neg (h : Good χ d x) : Good χ d (-x) := by
  intro hne
  rw [map_neg, χ.same (v.map_neg x), mul_neg, neg_sub_neg, v.map_sub_swap, v.map_neg]
  exact h (neg_ne_zero.mp hne)

end
end TarskiAx
