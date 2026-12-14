import PathInverse

/-!
A definable one-parameter implicit function theorem over ordered DC exponential
fields. The difference quotient is the restriction of a continuous function
through the diagonal. This gives a derivative without any completeness or
Archimedean hypothesis on the field.
-/
noncomputable section
open FirstOrder FirstOrder.Language OMA.TarskiH3 TarskiLift TarskiContract
open MvPolynomial Filter Topology Matrix
namespace TarskiDC.Reg
variable {M K : Type} [Field M] [Field K] [LinearOrder K] [IsOrderedRing K]
  {n : ℕ} {e : K → K}

omit [LinearOrder K] [IsOrderedRing K] in
theorem solve_column (A : Square K n) (v : Fin n → K) (k : Fin n) (u : K)
    (ha : A.det ≠ 0) (h : A.mulVec v = Pi.single k u) (i : Fin n) :
    v i = (A.adjugate i k / A.det) * u := by
  have he := congrArg (A.adjugate.mulVec) h
  rw [mulVec_mulVec,adjugate_mul,smul_mulVec,one_mulVec] at he
  have hi := congrFun he i
  rw [Pi.smul_apply,smul_eq_mul,single_apply_mul] at hi
  rw [div_mul_eq_mul_div,eq_div_iff ha,mul_comm]
  exact hi

variable [TopologicalSpace K] [OrderTopology K]

theorem deriv_of_secant {F G : K → K} {t : K} (hc : ContinuousAt G t)
    (hf : ∀ᶠ u in 𝓝 t, F u - F t = G u * (u-t)) : Deriv F t (G t) := by
  intro ε hε
  have he : ∀ᶠ u in 𝓝 t, |G u - G t| < ε :=
    hc.tendsto.eventually (eventually_abs_sub_lt (G t) hε)
  obtain ⟨r,rp,h⟩ := interval_small (hf.and he)
  refine ⟨r,rp,fun u hu => ?_⟩
  obtain ⟨heq,hlt⟩ := h u hu.le
  rw [heq,← sub_mul,abs_mul]
  exact mul_le_mul_of_nonneg_right hlt.le (abs_nonneg _)

theorem path_deriv (f : M →+* K) (he : ExpLaws e) (P : Fin n → Poly M n)
    (k : Fin n) (γ : K → Fin n → K) (x : Fin n → K) (t : K) (hc : ContinuousAt γ t)
    (hr : (jac f e P (γ t)).det ≠ 0)
    (hg : ∀ᶠ u in 𝓝 t, systemAt f e P (γ u) = systemAt f e P x + Pi.single k u)
    (p : Poly M n) :
    Deriv (fun s => ev f e p (γ s)) t (ev f e (D P k p) (γ t) / (jac f e P (γ t)).det) := by
  obtain ⟨A,ha,hd,hs⟩ := secant_matrix f he P
  obtain ⟨c,hc',hcd,hcs⟩ := secants f he p
  let g := fun u => (γ u,γ t)
  let G := fun u => ∑ j, c (g u) j * ((A (g u)).adjugate j k / (A (g u)).det)
  have hgc : ContinuousAt g t := hc.prodMk continuousAt_const
  have hdt : (A (g t)).det ≠ 0 := by rw [show g t = (γ t,γ t) from rfl,hd]; exact hr
  have hg' : ContinuousAt (fun u => (A (g u)).det) t := ha.matrix_det.continuousAt.comp hgc
  have hG : ContinuousAt G t := by
    unfold ContinuousAt G
    refine tendsto_finsetSum _ fun j _ => ?_
    have hj : ContinuousAt (fun u => c (g u) j) t :=
      ((continuous_apply j).comp hc').continuousAt.comp hgc
    have hk : ContinuousAt (fun u => (A (g u)).adjugate j k) t :=
      (ha.matrix_adjugate.matrix_elem j k).continuousAt.comp hgc
    exact hj.mul (hk.div hg' hdt)
  have hval : ev f e (D P k p) (γ t) / (jac f e P (γ t)).det = G t := by
    simp only [ev_D_div,G,g,hcd,hd]
  rw [hval]
  apply deriv_of_secant hG
  filter_upwards [hg,hg'.eventually_ne hdt] with u hu hd'
  have hua : (A (g u)).mulVec (γ u - γ t) = Pi.single k (u-t) := by
    rw [show (A (g u)).mulVec (γ u - γ t) =
      systemAt f e P (γ u) - systemAt f e P (γ t) from (hs _ _).symm,
      hu,hg.self_of_nhds,shift_sub]
  rw [hcs]
  unfold G
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_assoc]
  exact congrArg (c (g u) j * ·) (solve_column _ _ k _ hd' hua j)

theorem implicit_curve [L.Structure K] (f : M →+* K) (a : Agrees K) (dc : DC K)
    (he : ExpLaws (E : K → K)) : ImplicitLaw f E := by
  intro n P k x hk hr
  obtain ⟨γ,h0,hg,h⟩ := inverse_path f a dc he P k x hr
  refine ⟨γ,h0,h.self_of_nhds.1,hg,?_⟩
  filter_upwards [h,h.eventually_nhds] with t ht hn
  refine ⟨?_,path_deriv f he P k γ x t ht.1 ht.2.1 (hn.mono fun _ hu => hu.2.2)⟩
  simpa [systemAt,hk,ev,graph] using congrFun ht.2.2 k

end TarskiDC.Reg
#print axioms TarskiDC.Reg.implicit_curve
