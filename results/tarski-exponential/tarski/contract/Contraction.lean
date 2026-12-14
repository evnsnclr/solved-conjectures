import Mathlib

/-!
# Definable contractions over linearly ordered fields

Two kinds of unary cuts suffice for a fixed point on a closed cube with
Lipschitz constant at most one half. The field may be non-Archimedean.
Dimension zero is allowed. Definability of the cuts is left to the application.
-/

namespace TarskiContract

variable {n : ℕ} {K : Type*} [Field K] [LinearOrder K] [IsOrderedRing K]

/-- Closed cube with center `c` and radius `r`. -/
def cube (c : Fin n → K) (r : K) : Set (Fin n → K) :=
  {x | ∀ i, |x i - c i| ≤ r}

/-- Points with displacement at most `t` in every coordinate. -/
def approx (T : (Fin n → K) → Fin n → K) (c : Fin n → K) (r t : K) :
    Set (Fin n → K) :=
  {x | x ∈ cube c r ∧ ∀ i, |T x i - x i| ≤ t}

/-- Nonnegative tolerances admitting an approximate fixed point. -/
def errors (T : (Fin n → K) → Fin n → K) (c : Fin n → K) (r : K) : Set K :=
  {t | 0 ≤ t ∧ (approx T c r t).Nonempty}

/-- Eventual lower bounds on coordinate `i` as positive tolerances shrink. -/
def cut (T : (Fin n → K) → Fin n → K) (c : Fin n → K) (r : K) (i : Fin n) : Set K :=
  {b | ∃ t : K, 0 < t ∧ ∀ x ∈ approx T c r t, b ≤ x i}

variable {T : (Fin n → K) → Fin n → K} {c : Fin n → K} {r : K}

omit [IsOrderedRing K] in
theorem approx_mono {s t : K} (h : s ≤ t) : approx T c r s ⊆ approx T c r t :=
  fun _ hx => ⟨hx.1, fun i => (hx.2 i).trans h⟩

/-- Halving each feasible tolerance forces the greatest lower bound to be zero. -/
theorem approx_nonempty
    (hr : 0 ≤ r)
    (hmap : ∀ x ∈ cube c r, T x ∈ cube c r)
    (hcon : ∀ x ∈ cube c r, ∀ y ∈ cube c r, ∀ d : K, 0 ≤ d →
      (∀ i, |x i - y i| ≤ d) → ∀ i, |T x i - T y i| ≤ d / 2)
    (hinf : (errors T c r).Nonempty → BddBelow (errors T c r) →
      ∃ a, IsGLB (errors T c r) a) :
    ∀ t : K, 0 < t → (approx T c r t).Nonempty := by
  have hc : c ∈ cube c r := by
    intro i
    simpa using hr
  have her : r ∈ errors T c r := ⟨hr, c, hc, hmap c hc⟩
  obtain ⟨a, ha⟩ := hinf ⟨r, her⟩ ⟨0, fun _ hs => hs.1⟩
  have hdouble : a + a ≤ a := by
    apply ha.2
    intro s hs
    obtain ⟨hs, x, hx, hx'⟩ := hs
    have hm := hmap x hx
    have hh : s / 2 ∈ errors T c r :=
      ⟨div_nonneg hs (by norm_num), T x, hm, hcon (T x) hm x hx s hs hx'⟩
    linarith only [ha.1 hh]
  intro t ht
  by_contra hempty
  have hta : t ≤ a := by
    apply ha.2
    intro s hs
    obtain ⟨_, x, hx⟩ := hs
    exact le_of_not_gt fun hst => hempty ⟨x, approx_mono hst.le hx⟩
  linarith only [hta, ht, hdouble]

/-- Approximate fixed points at tolerance `t` differ by at most `4*t`.
The requested coordinate witnesses nonemptiness for the maximum. -/
theorem diameter
    (hcon : ∀ x ∈ cube c r, ∀ y ∈ cube c r, ∀ d : K, 0 ≤ d →
      (∀ i, |x i - y i| ≤ d) → ∀ i, |T x i - T y i| ≤ d / 2)
    {t : K} {x y : Fin n → K} (hx : x ∈ approx T c r t) (hy : y ∈ approx T c r t)
    (i : Fin n) : |x i - y i| ≤ 4 * t := by
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ (fun k => |x k - y k|)
    ⟨i, Finset.mem_univ i⟩
  refine (hj i (Finset.mem_univ i)).trans ?_
  have hc := hcon x hx.1 y hy.1 |x j - y j| (abs_nonneg _) (fun k => hj k (Finset.mem_univ k)) j
  have h₁ := abs_sub_le (x j) (T x j) (y j)
  rw [abs_sub_comm (x j) (T x j)] at h₁
  have h₂ := abs_sub_le (T x j) (T y j) (y j)
  linarith only [h₁, h₂, hx.2 j, hy.2 j, hc]

/-- A contraction has a fixed point provided the indicated bounded, nonempty
unary sets have their required endpoints in the field. -/
theorem fixed_point
    (hr : 0 ≤ r)
    (hmap : ∀ x ∈ cube c r, T x ∈ cube c r)
    (hcon : ∀ x ∈ cube c r, ∀ y ∈ cube c r, ∀ d : K, 0 ≤ d →
      (∀ i, |x i - y i| ≤ d) → ∀ i, |T x i - T y i| ≤ d / 2)
    (hinf : (errors T c r).Nonempty → BddBelow (errors T c r) →
      ∃ a, IsGLB (errors T c r) a)
    (hsup : ∀ i, (cut T c r i).Nonempty → BddAbove (cut T c r i) →
      ∃ b, IsLUB (cut T c r i) b) :
    ∃ x ∈ cube c r, T x = x := by
  have near := approx_nonempty hr hmap hcon hinf
  have lo (i : Fin n) : c i - r ∈ cut T c r i := by
    refine ⟨1, one_pos, fun x hx => ?_⟩
    linarith only [(abs_le.mp (hx.1 i)).1]
  have hi (i : Fin n) : c i + r ∈ upperBounds (cut T c r i) := by
    intro b hb
    obtain ⟨t, ht, hb⟩ := hb
    obtain ⟨x, hx⟩ := near t ht
    linarith only [hb x hx, (abs_le.mp (hx.1 i)).2]
  choose z hz using fun i => hsup i ⟨_, lo i⟩ ⟨_, hi i⟩
  have hzc : z ∈ cube c r := by
    intro i
    apply abs_le.mpr
    constructor <;> linarith only [(hz i).1 (lo i), (hz i).2 (hi i)]
  have close (t : K) (ht : 0 < t) (x : Fin n → K) (hx : x ∈ approx T c r t)
      (i : Fin n) : |z i - x i| ≤ 4 * t := by
    have hl : x i - 4 * t ∈ cut T c r i := by
      refine ⟨t, ht, fun y hy => ?_⟩
      linarith only [(abs_le.mp (diameter hcon hx hy i)).2]
    have hu : x i + 4 * t ∈ upperBounds (cut T c r i) := by
      intro b hb
      obtain ⟨s, hs, hb⟩ := hb
      obtain ⟨y, hy⟩ := near (min s t) (lt_min hs ht)
      have hys := approx_mono (min_le_left s t) hy
      have hyt := approx_mono (min_le_right s t) hy
      linarith only [hb y hys, (abs_le.mp (diameter hcon hyt hx i)).2]
    apply abs_le.mpr
    constructor <;> linarith only [(hz i).1 hl, (hz i).2 hu]
  refine ⟨z, hzc, ?_⟩
  funext i
  by_contra hne
  have hp := abs_pos.mpr (sub_ne_zero.mpr hne)
  let t := |T z i - z i| / 8
  have ht : 0 < t := by unfold t; positivity
  obtain ⟨x, hx⟩ := near t ht
  have hc := hcon z hzc x hx.1 (4 * t) (by positivity) (close t ht x hx) i
  have h₁ := abs_sub_le (T z i) (T x i) (z i)
  have h₂ := abs_sub_le (T x i) (x i) (z i)
  rw [abs_sub_comm (x i) (z i)] at h₂
  have hsmall : |T z i - z i| ≤ 7 * t := by
    linarith only [h₁, h₂, hx.2 i, close t ht x hx i, hc]
  unfold t at hsmall
  linarith only [hp, hsmall]

#print axioms fixed_point

end TarskiContract
