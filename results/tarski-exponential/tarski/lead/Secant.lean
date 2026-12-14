import DefFixed
import Difference
import GeneralJac

/-!
Exact continuous divided differences for exponential polynomials over ordered
fields. At the diagonal the coefficient matrix is the exponential Jacobian.
This supplies local estimates without metric completeness.
-/
noncomputable section
open FirstOrder FirstOrder.Language OMA.TarskiH3 TarskiLift TarskiContract
open MvPolynomial Filter Topology
namespace TarskiDC.Reg
variable {M K : Type} [Field M] [Field K] [LinearOrder K] [IsOrderedRing K]
  [TopologicalSpace K] [OrderTopology K] {n : ℕ} {e : K → K}

theorem exp_cont (h : ExpLaws e) : Continuous e := by
  apply continuous_iff_continuousAt.mpr
  intro x
  apply continuousAt_of_monotoneOn_of_image_mem_nhds (s := Set.univ)
    (h.inc.monotone.monotoneOn _) Filter.univ_mem
  apply Filter.mem_of_superset (Ioi_mem_nhds (h.pos x))
  exact fun y hy => by obtain ⟨z,hz⟩ := h.onto y hy; exact ⟨z,trivial,hz⟩

def slope (e : K → K) (z : K × K) :=
  if z.1 = z.2 then e z.1 else (e z.1 - e z.2) / (z.1 - z.2)

omit [IsOrderedRing K] [TopologicalSpace K] [OrderTopology K] in
theorem slope_diff (e : K → K) (x y : K) :
    slope e (x,y) * (x-y) = e x - e y := by
  by_cases h : x = y
  · simp [h]
  · simp [slope,h,div_mul_cancel₀ _ (sub_ne_zero.mpr h)]

theorem slope_cont (h : ExpLaws e) : Continuous (slope e) := by
  have he := exp_cont h
  have hb (x y : K) (hxy : y < x) :
      e y ≤ (e x - e y) / (x-y) ∧ (e x - e y) / (x-y) ≤ e x := by
    refine ⟨(le_div_iff₀ (sub_pos.mpr hxy)).mpr (exp_lower h x y), ?_⟩
    apply (div_le_iff₀ (sub_pos.mpr hxy)).mpr
    linarith only [exp_lower h y x]
  have bound (z : K × K) :
      min (e z.1) (e z.2) ≤ slope e z ∧ slope e z ≤ max (e z.1) (e z.2) := by
    rcases lt_trichotomy z.1 z.2 with a|a|a
    · rw [slope, if_neg a.ne, min_eq_left (h.inc a).le, max_eq_right (h.inc a).le,
        ← neg_div_neg_eq, neg_sub, neg_sub]
      exact hb _ _ a
    · simp [slope,a]
    · rw [slope, if_neg a.ne', min_eq_right (h.inc a).le,max_eq_left (h.inc a).le]
      exact hb _ _ a
  apply continuous_iff_continuousAt.mpr
  rintro ⟨x,y⟩
  by_cases hxy : x = y
  · subst y
    have lo := ((he.comp continuous_fst).min (he.comp continuous_snd)).tendsto (x,x)
    have hi := ((he.comp continuous_fst).max (he.comp continuous_snd)).tendsto (x,x)
    simp only [Function.comp_apply,min_self,max_self] at lo hi
    change Tendsto _ _ (𝓝 (slope e (x,x)))
    rw [show slope e (x,x) = e x by simp [slope] ]
    exact lo.squeeze hi (fun z => (bound z).1) (fun z => (bound z).2)
  · have ne : (x : K) - y ≠ 0 := sub_ne_zero.mpr hxy
    have hd : ContinuousAt (fun z : K × K => (e z.1 - e z.2) / (z.1 - z.2)) (x,y) :=
      ((he.comp continuous_fst).continuousAt.sub (he.comp continuous_snd).continuousAt).div
        (continuous_fst.continuousAt.sub continuous_snd.continuousAt) ne
    apply hd.congr
    filter_upwards [(continuous_fst.sub continuous_snd).continuousAt.eventually_ne ne] with z hz
    simp [slope,sub_ne_zero.mp hz]

variable (f : M →+* K)

theorem cont_eval (h : ExpLaws e) (p : Poly M n) : Continuous (fun x => ev f e p x) := by
  induction p using MvPolynomial.induction_on with
  | C c => simpa [ev] using (continuous_const (X := Fin n → K) (y := f c))
  | add p q hp hq => simp only [ev,eval₂_add]; exact hp.add hq
  | mul_X p j hp =>
    have hc : Continuous (fun x : Fin n → K => graph e id x j) := by
      rcases j with i|i
      · exact continuous_apply _
      · exact (exp_cont h).comp (continuous_apply i)
    simp only [ev,eval₂_mul,eval₂_X]; exact hp.mul hc

theorem secants (h : ExpLaws e) (p : Poly M n) :
    ∃ c : (Fin n → K) × (Fin n → K) → Fin n → K, Continuous c ∧
      (∀ x, c (x,x) = grad f e p x) ∧
      ∀ x y, ev f e p x - ev f e p y = ∑ j, c (x,y) j * (x j-y j) := by
  classical
  have coord (i : Coordinates n n) :
      ∃ c : (Fin n → K) × (Fin n → K) → Fin n → K, Continuous c ∧
        (∀ x, c (x,x) = grad f e (X i : Poly M n) x) ∧
        ∀ x y, graph e id x i - graph e id y i = ∑ j, c (x,y) j * (x j-y j) := by
    rcases i with i|i
    · refine ⟨fun _ => Pi.single i 1, continuous_const, fun x => (grad_coord _ _ _ _).symm, ?_⟩
      intro x y
      simp [Pi.single_apply,ite_mul,graph]
    · refine ⟨fun z => Pi.single i (slope e (z.1 i,z.2 i)), ?_, ?_, ?_⟩
      · apply continuous_pi
        intro j
        by_cases hji : j = i
        · subst j
          simp only [Pi.single_eq_same]
          exact (slope_cont h).comp (((continuous_apply i).comp continuous_fst).prodMk
            ((continuous_apply i).comp continuous_snd))
        · simp only [Pi.single_eq_of_ne hji]
          exact continuous_const
      · intro x
        funext j
        by_cases hji : j = i
        · subst j; simp [grad,ev,graph,slope]
        · simp [grad,ev,hji,Ne.symm hji]
      · intro x y
        simp [Pi.single_apply,ite_mul,graph,slope_diff]
  induction p using MvPolynomial.induction_on with
  | C c =>
    refine ⟨fun _ => 0, continuous_const, fun x => ?_, fun x y => by simp [ev]⟩
    ext; simp [grad,ev]
  | add p q hp hq =>
    obtain ⟨a,ac,ad,as⟩ := hp
    obtain ⟨b,bc,bd,bs⟩ := hq
    refine ⟨fun z => a z + b z,ac.add bc,fun x => ?_,fun x y => ?_⟩
    · simp only [ad,bd]; ext; simp [grad,ev]; ring
    · simp only [Pi.add_apply,add_mul,Finset.sum_add_distrib,← as,← bs,ev,eval₂_add]
      ring
  | mul_X p i hp =>
    obtain ⟨a,ac,ad,as⟩ := hp
    obtain ⟨b,bc,bd,bs⟩ := coord i
    have hi : Continuous (fun x : Fin n → K => graph e id x i) := by
      simpa [ev] using cont_eval f h (X i : Poly M n)
    refine ⟨fun z => graph e id z.1 i • a z + ev f e p z.2 • b z,
      ((hi.comp continuous_fst).smul ac).add (((cont_eval f h p).comp continuous_snd).smul bc),
      fun x => ?_,fun x y => ?_⟩
    · simp only [ad,bd]
      ext j
      simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,grad,ev,pderiv_mul,
        eval₂_mul,eval₂_add,eval₂_X]
      ring
    · simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,mul_assoc,Finset.sum_add_distrib,
        ← Finset.mul_sum,← as,← bs,ev,eval₂_mul,eval₂_X]
      ring

theorem secant_matrix (h : ExpLaws e) (P : Fin n → Poly M n) :
    ∃ A : (Fin n → K) × (Fin n → K) → Matrix (Fin n) (Fin n) K,
      Continuous A ∧ (∀ x, A (x,x) = jac f e P x) ∧
      ∀ x y, (fun i => ev f e (P i) x - ev f e (P i) y) = (A (x,y)).mulVec (x-y) := by
  choose c hc hd hs using fun i => secants f h (P i)
  refine ⟨fun z => Matrix.of fun i => c i z, ?_, ?_, ?_⟩
  · exact continuous_matrix fun i j => (continuous_apply j).comp (hc i)
  · intro x
    ext i j
    exact congrFun (hd i x) j
  · intro x y
    funext i
    exact hs i x y

end TarskiDC.Reg
#print axioms TarskiDC.Reg.secant_matrix
