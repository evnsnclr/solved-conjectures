import RegularReal

/-! A single polynomial equation with parameters suffices to copy the
finite diagram of an ordered field with one additional unary operation.
Each strict inequality has an extra variable for the square root of the
inverse difference. The coordinates of these witnesses are unconstrained
by the unary operation. -/

open TarskiLift MvPolynomial
noncomputable section
namespace TarskiDC

def PolynomialBack {M N : Type} [Field M] [Field N] (e : M → M) (d : N → N)
    (f : M →+* N) : Prop :=
  ∀ (n : ℕ) (p : MvPolynomial (Coordinates n n) M),
    (∃ x : Fin n → N, eval₂ f (graph d id x) p = 0) →
      ∃ y : Fin n → M, eval (graph e id y) p = 0

variable {M N : Type} [Field M] [LinearOrder M] [IsOrderedRing M] [Field N]
  {e : M → M} {d : N → N} {f : M →+* N}

/-- Keep exactly the equations true of the given tuple and take their sum
of squares. The ordered field on the receiving side separates the summands. -/
theorem PolynomialBack.simultaneous (hp : PolynomialBack e d f) {n : ℕ}
    (v : Fin n → N) (T : Finset (MvPolynomial (Coordinates n n) M)) :
    ∃ w : Fin n → M, ∀ p ∈ T, eval₂ f (graph d id v) p = 0 → eval (graph e id w) p = 0 := by
  classical
  let t := T.filter fun p => eval₂ f (graph d id v) p = 0
  have h : eval₂ f (graph d id v) (∑ p ∈ t, p*p) = 0 := by
    rw [eval₂_sum]
    refine Finset.sum_eq_zero fun p hpt => ?_
    rw [eval₂_mul, (Finset.mem_filter.mp hpt).2, zero_mul]
  obtain ⟨w, hw⟩ := hp n _ ⟨v,h⟩
  simp only [map_sum, map_mul] at hw
  exact ⟨w, fun p hpt hpv => (Finset.sum_mul_self_eq_zero_iff t
    (eval (graph e id w))).mp hw p (Finset.mem_filter.mpr ⟨hpt,hpv⟩)⟩

variable [LinearOrder N] [IsOrderedRing N]

theorem PolynomialBack.partial (hp : PolynomialBack e d f) (hf : StrictMono f)
    (hsq : ∀ x : N, 0 < x → ∃ y : N, y^2 = x) (s : Finset N) :
    ∃ g : N → M,
      (∀ x, f x ∈ s → g (f x) = x) ∧
      (∀ z ∈ s, z = 0 → g z = 0) ∧
      (∀ z ∈ s, z = 1 → g z = 1) ∧
      (∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, z = x+y → g z = g x + g y) ∧
      (∀ x ∈ s, ∀ z ∈ s, z = -x → g z = -g x) ∧
      (∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, z = x*y → g z = g x * g y) ∧
      (∀ x ∈ s, ∀ y ∈ s, x ≤ y ↔ g x ≤ g y) ∧
      (∀ x ∈ s, ∀ z ∈ s, z = d x → g z = e (g x)) := by
  classical
  let I := ↥s ⊕ (↥s × ↥s)
  let n := Fintype.card I
  let ι : I ≃ Fin n := Fintype.equivFin I
  let u (x y : ↥s) : N := if h : x.val < y.val then
    (hsq _ (inv_pos.mpr (sub_pos.mpr h))).choose else 0
  have hu (x y : ↥s) (h : x.val < y.val) : u x y ^ 2 * (y.val - x.val) = 1 := by
    rw [show u x y = _ from dif_pos h, (hsq _ (inv_pos.mpr (sub_pos.mpr h))).choose_spec,
      inv_mul_cancel₀ (sub_pos.mpr h).ne']
  let v : Fin n → N := Sum.elim (fun x : ↥s => x.val) (fun p : ↥s × ↥s => u p.1 p.2) ∘ ι.symm
  let A (x : ↥s) : MvPolynomial (Coordinates n n) M := X (.inl (ι (.inl x)))
  let D (x : ↥s) : MvPolynomial (Coordinates n n) M := X (.inr (ι (.inl x)))
  let W (x y : ↥s) : MvPolynomial (Coordinates n n) M := X (.inl (ι (.inr (x,y))))
  let B (x y z : ↥s) : Finset (MvPolynomial (Coordinates n n) M) :=
    { A x - C (Function.invFun f x.val), A z - (A x + A y), A z - (-A x),
      A z - A x * A y, W x y ^ 2 * (A y - A x) - 1, A z - D x }
  let T := Finset.univ.biUnion (fun t : ↥s × ↥s × ↥s => B t.1 t.2.1 t.2.2)
  obtain ⟨w, hw⟩ := hp.simultaneous v T
  have test (x y z : ↥s) (p) (h : p ∈ B x y z) :
      eval₂ f (graph d id v) p = 0 → eval (graph e id w) p = 0 :=
    hw p (Finset.mem_biUnion.mpr ⟨(x,y,z), Finset.mem_univ _, h⟩)
  let g (x : N) : M := if hx : x ∈ s then w (ι (.inl ⟨x,hx⟩)) else 0
  have va (x : ↥s) : eval₂ f (graph d id v) (A x) = x.val := by
    simp [A, graph, v]
  have vd (x : ↥s) : eval₂ f (graph d id v) (D x) = d x.val := by
    simp [D, graph, v]
  have vw (x y : ↥s) : eval₂ f (graph d id v) (W x y) = u x y := by
    simp [W, graph, v]
  have wa (x : ↥s) : eval (graph e id w) (A x) = g x.val := by
    simp [A, graph, g, x.property]
  have wd (x : ↥s) : eval (graph e id w) (D x) = e (g x.val) := by
    simp [D, graph, g, x.property]
  have fix (x : M) (hx : f x ∈ s) : g (f x) = x := by
    let i : ↥s := ⟨f x,hx⟩
    have hi : Function.invFun f i.val = x := Function.leftInverse_invFun hf.injective x
    have h := test i i i (A i - C (Function.invFun f i.val)) (by simp [B])
    rw [eval₂_sub, va, eval₂_C, hi, sub_eq_zero, map_sub, wa, eval_C, sub_eq_zero] at h
    exact h rfl
  have lt (x y : ↥s) (hxy : x.val < y.val) : g x.val < g y.val := by
    have h := test x y x (W x y ^ 2 * (A y - A x) - 1) (by simp [B])
    simp only [eval₂_sub, eval₂_mul, eval₂_pow, eval₂_one, vw, va, sub_eq_zero,
      map_sub, map_mul, map_pow, map_one, wa] at h
    have hpos : 0 < eval (graph e id w) (W x y) ^ 2 * (g y.val - g x.val) := by
      rw [h (hu x y hxy)]
      exact zero_lt_one
    exact sub_pos.mp (pos_of_mul_pos_right hpos (sq_nonneg _))
  refine ⟨g, fix, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ hz rfl
    simpa using fix 0 (by simpa using hz)
  · rintro _ hz rfl
    simpa using fix 1 (by simpa using hz)
  · intro x hx y hy z hz
    let i : ↥s := ⟨x,hx⟩
    let j : ↥s := ⟨y,hy⟩
    let k : ↥s := ⟨z,hz⟩
    have h := test i j k (A k - (A i + A j)) (by simp [B])
    simpa only [eval₂_sub, eval₂_add, va, map_sub, map_add, wa, sub_eq_zero] using h
  · intro x hx z hz
    let i : ↥s := ⟨x,hx⟩
    let k : ↥s := ⟨z,hz⟩
    have h := test i i k (A k - (-A i)) (by simp [B])
    simpa only [eval₂_sub, eval₂_neg, va, map_sub, map_neg, wa, sub_eq_zero] using h
  · intro x hx y hy z hz
    let i : ↥s := ⟨x,hx⟩
    let j : ↥s := ⟨y,hy⟩
    let k : ↥s := ⟨z,hz⟩
    have h := test i j k (A k - A i * A j) (by simp [B])
    simpa only [eval₂_sub, eval₂_mul, va, map_sub, map_mul, wa, sub_eq_zero] using h
  · intro x hx y hy
    constructor
    · intro h
      rcases h.eq_or_lt with rfl | hlt
      · exact le_rfl
      · exact (lt ⟨x,hx⟩ ⟨y,hy⟩ hlt).le
    · exact fun h => le_of_not_gt fun hlt => (lt ⟨y,hy⟩ ⟨x,hx⟩ hlt).not_ge h
  · intro x hx z hz
    let i : ↥s := ⟨x,hx⟩
    let k : ↥s := ⟨z,hz⟩
    have h := test i i k (A k - D i) (by simp [B])
    simpa only [eval₂_sub, va, vd, map_sub, wa, wd, sub_eq_zero] using h

#print axioms TarskiDC.PolynomialBack.partial
end TarskiDC
