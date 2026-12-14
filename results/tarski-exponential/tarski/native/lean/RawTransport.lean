import RawStatement
import CrossRaw
import Frozen

/-! Arithmetic statements about a raw ordered exponential field transfer
under an isomorphism preserving its explicitly specified operations. -/
noncomputable section
namespace TarskiRaw

variable {R : Type} {zero one : R} {add mul : R → R → R} {neg e : R → R}
    (g : R → ℝ) (g0 : g zero = 0) (g1 : g one = 1)
    (ga : ∀ x y, g (add x y) = g x + g y)
    (gm : ∀ x y, g (mul x y) = g x * g y) (gn : ∀ x, g (neg x) = -g x)

include g0 g1 ga in
theorem transfer_nat (k : ℕ) :
    g (ofNat zero one add k) = ofNat (0 : ℝ) 1 (· + ·) k := by
  induction k with
  | zero => exact g0
  | succ k ih =>
    change g (add (ofNat zero one add k) one) = ofNat (0 : ℝ) 1 (· + ·) k + 1
    rw [ga,ih,g1]

include g0 g1 ga gn in
theorem transfer_int (k : Int) :
    g (ofInt zero one add neg k) = ofInt (0 : ℝ) 1 (· + ·) Neg.neg k := by
  cases k with
  | ofNat k => exact transfer_nat g g0 g1 ga k
  | negSucc k =>
    change g (neg (ofNat zero one add (k+1))) = -ofNat (0 : ℝ) 1 (· + ·) (k+1)
    rw [gn,transfer_nat g g0 g1 ga]

include g0 ga in
theorem transfer_sum {n : ℕ} (u : Fin n → R) :
    g (sum zero add u) = sum (0 : ℝ) (· + ·) (g ∘ u) := by
  induction n with
  | zero => exact g0
  | succ k ih =>
    change g (add (u 0) (sum zero add (u ∘ Fin.succ))) =
      g (u 0) + sum (0 : ℝ) (· + ·) (g ∘ (u ∘ Fin.succ))
    rw [ga,ih]

include g0 g1 ga gm gn in
theorem transfer_eval {n : ℕ} (p : Expr n) (v : Fin n → R) :
    g (eval zero one add mul neg p v) =
      eval (0 : ℝ) 1 (· + ·) (· * ·) Neg.neg p (g ∘ v) := by
  induction p with
  | zero => exact g0
  | one => exact g1
  | var i => rfl
  | add p q hp hq => exact (ga _ _).trans (congrArg₂ (· + ·) hp hq)
  | mul p q hp hq => exact (gm _ _).trans (congrArg₂ (· * ·) hp hq)
  | neg p hp => exact (gn _).trans (congrArg Neg.neg hp)

include g0 g1 ga gm gn in
theorem transfer (inj : ∀ x y, g x = g y → x = y) (surj : ∀ y, ∃ x, g x = y)
    (ge : ∀ x, g (e x) = Real.exp (g x)) (hs : Statement R zero one add mul neg e) :
    Statement ℝ 0 1 (· + ·) (· * ·) Neg.neg Real.exp := by
  intro n x hx
  choose z hz using fun i => surj (x i)
  have hi (m : Fin n → Int)
      (he : sum zero add (fun i => mul (ofInt zero one add neg (m i)) (z i)) = zero) :
      ∀ i, m i = Int.ofNat 0 := by
    apply hx m
    have h := (congrArg g he).trans g0
    rw [transfer_sum g g0 ga] at h
    simpa only [Function.comp_def,gm,transfer_int g g0 g1 ga gn,hz] using h
  obtain ⟨v,hv,ha⟩ := hs n z hi
  refine ⟨g ∘ v,?_,?_⟩
  · intro i
    obtain ⟨j,hj⟩ := hv i
    refine ⟨j,?_⟩
    rcases hj with he|he
    · exact Or.inl ((congrArg g he).trans (hz j))
    · exact Or.inr ((congrArg g he).trans ((ge _).trans (congrArg Real.exp (hz j))))
  · intro p hp w
    choose u hu using fun i => surj (w i)
    have h := inj _ _ (((transfer_eval g g0 g1 ga gm gn p v).trans hp).trans g0.symm)
    rw [← (funext hu : g ∘ u = w),← transfer_eval g g0 g1 ga gm gn,ha p h u,g0]

end TarskiRaw
#print axioms TarskiRaw.transfer
