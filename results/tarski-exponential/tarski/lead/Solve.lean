import Estimate
import GeneralPath

/-! Local surjectivity, uniqueness and a continuity estimate by definable contraction. -/
noncomputable section
open FirstOrder FirstOrder.Language OMA.TarskiH3 TarskiLift TarskiContract
open MvPolynomial Filter Topology Matrix
namespace TarskiDC.Reg
variable {M K : Type} [Field M] [Field K] [LinearOrder K] [IsOrderedRing K]
  {n : ℕ} {F : (Fin n → K) → Fin n → K} {B : Square K n} {x : Fin n → K}
  {r : K}

theorem Estimate.close (h : Estimate F B x r)
    {z w : Fin n → K} (hz : z ∈ cube x r) (hw : w ∈ cube x r) {ε : K}
    (he : ∀ i, |B.mulVec (F z - F w) i| ≤ ε) (i : Fin n) :
    |z i - w i| ≤ 2 * ε := by
  obtain ⟨j,_,hmax⟩ := Finset.exists_max_image Finset.univ (fun l => |z l - w l|)
    ⟨i,Finset.mem_univ _⟩
  have hle (l) := hmax l (Finset.mem_univ l)
  have hj := h z hz w hw _ (abs_nonneg _) hle j
  change |z j - w j - B.mulVec (F z - F w) j| ≤ |z j - w j| / 2 at hj
  have ht := abs_add_le (z j - w j - B.mulVec (F z - F w) j) (B.mulVec (F z - F w) j)
  rw [sub_add_cancel] at ht
  exact (hle i).trans (by linarith only [hj,ht,he j])

theorem Estimate.inj (h : Estimate F B x r)
    {z w : Fin n → K} (hz : z ∈ cube x r) (hw : w ∈ cube x r) (he : F z = F w) :
    z = w := by
  funext i
  have hi := h.close hz hw (ε := 0) (by intro l; rw [he]; simp) i
  simpa [sub_eq_zero] using hi

variable [L.Structure K]

theorem solve_near (f : M →+* K) (a : Agrees K) (dc : DC K) (P : Fin n → Poly M n)
    (hr : (jac f E P x).det ≠ 0) (hp : 0 < r)
    (h : Estimate (systemAt f E P) (jac f E P x)⁻¹ x r)
    (y : Fin n → K)
    (hy : ∀ i, |((jac f E P x)⁻¹).mulVec (y - systemAt f E P x) i| ≤ r / 2) :
    ∃ z ∈ cube x r, systemAt f E P z = y := by
  let J := jac f E P x
  let B := J⁻¹
  let F := systemAt f E P
  let T := fun z => z - B.mulVec (F z - y)
  have htd : Defs.CoordinatesDef T := by
    intro α u i
    apply Defs.sub a (Defs.var (u i))
    refine Defs.sum a (u := fun v j => B i j * (F (v ∘ u) j - y j)) Finset.univ ?_
    intro j
    exact Defs.mul a (Defs.const _) (Defs.sub a (ev_term f a (P j) u) (Defs.const _))
  have hc : ∀ z ∈ cube x r, ∀ w ∈ cube x r, ∀ d : K, 0 ≤ d →
      (∀ i, |z i - w i| ≤ d) → ∀ i, |T z i - T w i| ≤ d / 2 := by
    intro z hz w hw d hd hd' i
    have heq : T z - T w = z-w - B.mulVec (F z - F w) := by
      simp only [T,mulVec_sub]
      abel
    change |(T z - T w) i| ≤ d / 2
    rw [heq]
    exact h z hz w hw d hd hd' i
  have hx : x ∈ cube x r := fun i => by simp [hp.le]
  have htx : T x - x = B.mulVec (y - F x) := by
    simp only [T,mulVec_sub]
    abel
  have hm (z) (hz : z ∈ cube x r) : T z ∈ cube x r := by
    intro i
    have h1 := hc z hz x hx r hp.le hz i
    have h2 : |T x i - x i| ≤ r / 2 := by
      change |(T x - x) i| ≤ r / 2
      rw [htx]
      exact hy i
    have ht := abs_add_le (T z i - T x i) (T x i - x i)
    rw [sub_add_sub_cancel] at ht
    linarith
  obtain ⟨z,hz,he⟩ := Defs.definable_fixed a dc htd hp.le hm hc
  have hz' : B.mulVec (F z - y) = 0 := sub_eq_self.mp he
  have hz'' := congrArg (J.mulVec) hz'
  rw [mulVec_mulVec, show J * B = 1 from J.mul_nonsing_inv (isUnit_iff_ne_zero.mpr hr),
    one_mulVec,mulVec_zero] at hz''
  exact ⟨z,hz,sub_eq_zero.mp hz''⟩

end TarskiDC.Reg
#print axioms TarskiDC.Reg.solve_near
