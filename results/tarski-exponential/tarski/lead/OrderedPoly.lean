import RegularPassage

/-!
Definable calculus for univariate polynomials in arbitrary ordered DC fields.
A polynomial which cannot vanish in the field has constant sign there.
-/
noncomputable section
open FirstOrder FirstOrder.Language OMA.TarskiH3 Filter Topology Polynomial
namespace TarskiDC.Reg
variable {K : Type} [Field K] [LinearOrder K] [IsOrderedRing K]
    [TopologicalSpace K] [OrderTopology K]

theorem polynomial_deriv (p : K[X]) (x : K) :
    Deriv (fun y => p.eval y) x (p.derivative.eval x) := by
  have hd : X - C x ∣ p - C (p.eval x) :=
    dvd_iff_isRoot.mpr (by simp [IsRoot])
  obtain ⟨q,hq⟩ := hd
  have he := congrArg (fun r : K[X] => (derivative r).eval x) hq
  simp [derivative_mul] at he
  rw [he]
  apply deriv_of_secant q.continuousAt
  filter_upwards with y
  simpa [mul_comm] using congrArg (fun r : K[X] => r.eval y) hq

variable [L.Structure K]

omit [TopologicalSpace K] [OrderTopology K] in
theorem polynomial_term {α : Type} (a : Agrees K) (p : K[X]) (i : α) :
    Defs.Td fun v : α → K => p.eval (v i) := by
  induction p using Polynomial.induction_on with
  | C c => simp only [eval_C]; exact Defs.const _
  | add p q hp hq => simp only [eval_add]; exact Defs.add a hp hq
  | monomial n c ih =>
    rw [pow_succ,← mul_assoc]
    simp only [eval_mul,eval_X] at ih ⊢
    exact Defs.mul a ih (Defs.var i)

/-- A crossing from weakly negative to positive forces a zero. -/
theorem polynomial_cross (a : Agrees K) (dc : DC K) (p : K[X]) {l r : K}
    (h : l < r) (hl : p.eval l ≤ 0) (hr : 0 < p.eval r) :
    ∃ z : K, p.eval z = 0 := by
  let S : Set (Fin 1 → K) := {v | v 0 ∈ Set.Icc l r ∧ p.eval (v 0) ≤ 0}
  have hs : (Set.univ : Set K).Definable L S :=
    Defs.conj (Defs.conj (Defs.le a (Defs.const l) (Defs.var 0))
      (Defs.le a (Defs.var 0) (Defs.const r))) (Defs.le a (polynomial_term a p 0) (Defs.const 0))
  have hcl : IsClosed S := (isClosed_Icc.preimage (continuous_apply 0)).inter
    (isClosed_le (p.continuous.comp (continuous_apply 0)) continuous_const)
  have hb : ∀ v ∈ S, ∀ i : Fin 1, l ≤ v i ∧ v i ≤ r := by
    intro v hv i
    rw [Subsingleton.elim i 0]
    exact hv.1
  have hn : S.Nonempty := ⟨fun _ => l,⟨le_rfl,h.le⟩,hl⟩
  obtain ⟨z,hz,hm⟩ := Extreme.maximum a dc hb hn hs hcl
    (Set.DefinableFun.proj L (i := 0)) (continuous_apply 0).continuousOn
  refine ⟨z 0,hz.2.eq_or_lt.resolve_right fun hneg => ?_⟩
  have hz' : z 0 < r := hz.1.2.lt_of_ne (fun e => hr.not_ge (e ▸ hz.2))
  have hp : ∀ᶠ y in 𝓝[>] (z 0), p.eval y < 0 :=
    mem_nhdsWithin_of_mem_nhds (p.continuousAt.preimage_mem_nhds (gt_mem_nhds hneg))
  obtain ⟨y,hy,hzy,hyr⟩ := (hp.and (show ∀ᶠ y in 𝓝[>] (z 0), z 0 < y ∧ y < r from
    Ioo_mem_nhdsGT hz')).exists
  exact hzy.not_ge (hm (fun _ => y) ⟨⟨hz.1.1.trans hzy.le,hyr.le⟩,hy.le⟩)

theorem polynomial_positive (a : Agrees K) (dc : DC K) (p : K[X]) (hp : 0 < p.eval 0)
    (hn : ∀ z, p.eval z ≠ 0) (y : K) : 0 < p.eval y := by
  by_contra! hy
  have hy' : p.eval y < 0 := hy.lt_of_ne (hn y)
  rcases lt_trichotomy y 0 with h|h|h
  · obtain ⟨z,hz⟩ := polynomial_cross a dc p h hy hp
    exact hn z hz
  · subst y; exact hp.not_ge hy
  · obtain ⟨z,hz⟩ := polynomial_cross a dc (-p) h (by simpa using hp.le)
      (by simpa using hy')
    exact hn z (by simpa using hz)

theorem polynomial_critical (a : Agrees K) (dc : DC K) (p : K[X]) {l r x : K}
    (hl : 0 < p.eval l) (hr : 0 < p.eval r) (hx : x ∈ Set.Icc l r) (hz : p.eval x = 0) :
    ∃ z, p.eval z ≤ 0 ∧ p.derivative.eval z = 0 := by
  let S : Set (Fin 1 → K) := {v | v 0 ∈ Set.Icc l r}
  have hs : (Set.univ : Set K).Definable L S :=
    Defs.conj (Defs.le a (Defs.const l) (Defs.var 0))
      (Defs.le a (Defs.var 0) (Defs.const r))
  have hcl : IsClosed S := isClosed_Icc.preimage (continuous_apply 0)
  have hb : ∀ v ∈ S, ∀ i : Fin 1, l ≤ v i ∧ v i ≤ r := by
    intro v hv i
    rw [Subsingleton.elim i 0]
    exact hv
  have hn : S.Nonempty := ⟨fun _ => x,hx⟩
  have hd : (Set.univ : Set K).DefinableFun L (fun v : Fin 1 → K => p.eval (v 0)) :=
    Set.TermDefinable.definable_tupleGraph _ _ (polynomial_term a p 0)
  obtain ⟨z,hz',hm⟩ := Extreme.minimum a dc hb hn hs hcl hd
    (p.continuous.comp (continuous_apply 0)).continuousOn
  have he : p.eval (z 0) ≤ 0 := (hm (fun _ => x) hx).trans_eq hz
  have h1 : l < z 0 := hz'.1.lt_of_ne fun e => hl.not_ge (e.symm ▸ he)
  have h2 : z 0 < r := hz'.2.lt_of_ne fun e => hr.not_ge (e ▸ he)
  exact ⟨z 0,he,(polynomial_deriv p _).zero_of_min
    (mem_of_superset (Icc_mem_nhds h1 h2) (fun y hy => hm (fun _ => y) hy))⟩

end TarskiDC.Reg
#print axioms TarskiDC.Reg.polynomial_positive
#print axioms TarskiDC.Reg.polynomial_critical
