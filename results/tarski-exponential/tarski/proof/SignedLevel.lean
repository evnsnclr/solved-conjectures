import SignedCurve

/-! Every point of a sphere section defined over the coefficient field
of a regular projected curve is a regular root over that field, even if
the sphere is tangent to the curve. The differential-ideal argument
also covers non-Archimedean DC fields without o-minimality. -/
noncomputable section
namespace TarskiDC.Reg.Signed
open FirstOrder FirstOrder.Language OMA.TarskiH3 Filter MvPolynomial TarskiLift
open scoped Topology

variable {M K : Type} [Field M] [Field K] {n : ℕ}

def RegularOn (f : M →+* K) (d : K → K) (s : Fin n → Bool) (x : Fin n → K) : Prop :=
  ∃ P : Fin n → Poly M n, (∀ i, Clean s (P i)) ∧ (∀ i, ev f d (P i) x = 0) ∧
    (jac f d P x).det ≠ 0

def Descends (f : M →+* K) (d : K → K) (s : Fin n → Bool) : Prop :=
  ∀ x, RegularOn f d s x → ∃ y, f ∘ y = x

variable (f : M →+* K) (d : K → K) (P : Fin n → Poly M n) (k : Fin n)

theorem replace_regular {s : Fin n → Bool} {x : Fin n → K} {g : Poly M n}
    (hP : ∀ i, Clean s (P i)) (hx : x ∈ curve f d P k)
    (hg : Clean s g) (he : ev f d g x = 0) (hr : ev f d (D P k g) x ≠ 0) :
    RegularOn f d s x := by
  refine ⟨_,clean_update s hP k hg,?_,?_⟩
  · intro i
    by_cases h : i = k
    · subst i; simpa using he
    · rw [Function.update_of_ne h]
      exact hx i h
  · rwa [← ev_detPoly]

theorem slice_regular {s : Fin n → Bool} {x : Fin n → K} {t : M}
    (hP : ∀ i, Clean s (P i)) (hk : P k = X (.inl k))
    (hx : x ∈ curve f d P k) (ht : x k = f t) (hr : (jac f d P x).det ≠ 0) :
    RegularOn f d s x := by
  refine replace_regular f d P k hP hx (g := X (.inl k) - C t) (by simp [Clean]) ?_ ?_
  · simp [ev,graph,ht]
  · have hc : jac f d (Function.update P k (X (.inl k) - C t)) x = jac f d P x := by
      ext i j
      by_cases h : i = k
      · subst i; simp [jac,grad,hk]
      · simp [jac,Function.update_of_ne h]
    rwa [D,ev_detPoly,hc]

variable [L.Structure K] [LinearOrder K] [IsOrderedRing K] [TopologicalSpace K] [OrderTopology K]

theorem max_coord (ha : Agrees K) (dc : DC K) {S : Set (Fin n → K)} (hS : CompactData S)
    (hne : S.Nonempty) : ∃ x ∈ S, ∀ y ∈ S, y k ≤ x k := by
  obtain ⟨hd,hc,l,u,hb⟩ := hS
  exact Extreme.maximum ha dc hb hne hd hc
    (Set.TermDefinable.definable_tupleGraph _ _ (Defs.var k)) (continuous_apply k).continuousOn

theorem min_coord (ha : Agrees K) (dc : DC K) {S : Set (Fin n → K)} (hS : CompactData S)
    (hne : S.Nonempty) : ∃ x ∈ S, ∀ y ∈ S, x k ≤ y k := by
  obtain ⟨hd,hc,l,u,hb⟩ := hS
  exact Extreme.minimum ha dc hb hne hd hc
    (Set.TermDefinable.definable_tupleGraph _ _ (Defs.var k)) (continuous_apply k).continuousOn

/-- Propagate a finite differential subsystem from an arbitrary common
zero. This strengthens the initial-point case of Reg.preserve_path. -/
theorem system_grows (ha : Agrees K) (dc : DC K) (hE : ExpLaws (E : K → K))
    (hk : P k = X (.inl k)) {m : ℕ} (q : Fin m → Poly M n) (c : Fin m → Fin m → Poly M n)
    (he : ∀ i x, ev f E (D P k (q i)) x = ∑ j, ev f E (c i j) x * ev f E (q j) x)
    (a : Fin n → K) (hq : ∀ i, ev f E (q i) a = 0) (hreg : (jac f E P a).det ≠ 0) :
    ∃ y : Fin n → K, (∀ i, ev f E (q i) y = 0) ∧ a k < y k := by
  have hd := exp_cont hE
  obtain ⟨γ,h0,hc,hg,hpath⟩ := implicit_curve f ha dc hE n P k a hk hreg
  have hder := hpath.mono fun _ h => h.2
  let u (i : Fin m) (t : K) := ev f E (q i) (γ t)
  let B (i j : Fin m) (t : K) := ev f E (c i j) (γ t) / (jac f E P (γ t)).det
  have hud : ∀ i, Unary (u i) := fun i => ev_path_def f ha γ hg (q i)
  have hu0 (i) : u i 0 = 0 := by rw [show u i 0 = ev f E (q i) (γ 0) from rfl, h0, hq]
  have hB (i j) : ContinuousAt (B i j) 0 :=
    ((ev_cont f E hd (c i j)).continuousAt.comp hc).div
      ((jac_cont f hd P).continuousAt.comp hc) (by simpa [h0] using hreg)
  have hu : ∀ᶠ t in 𝓝 (0:K), ∀ i, Deriv (u i) t (∑ j, B i j t * u j t) := by
    filter_upwards [hder] with t ht
    intro i
    have h := ht (q i)
    rw [he, Finset.sum_div] at h
    have e : (∑ j, B i j t * u j t) =
        ∑ j, (ev f E (c i j) (γ t) * ev f E (q j) (γ t)) / (jac f E P (γ t)).det := by
      apply Finset.sum_congr rfl
      intro j _
      unfold B u
      ring
    rw [e]
    exact h
  have hz := linear_zero ha dc (ScalarRules.ofDC ha dc) u B hud hu0 hB hu
  obtain ⟨r,rp,hr⟩ := symm_interval (hz.and hpath)
  have ht := hr r ⟨by linarith,le_rfl⟩
  exact ⟨γ r,ht.1,by rw [ht.2.1]; exact lt_add_of_pos_right _ rp⟩

theorem level_regular (ha : Agrees K) (dc : DC K) (hE : ExpLaws (E : K → K))
    {s : Fin n → Bool} (hP : ∀ i, Clean s (P i)) (hk : P k = X (.inl k))
    (hr : ∀ y ∈ curve f E P k, (jac f E P y).det ≠ 0)
    {x : Fin n → K} (hx : x ∈ curve f E P k) {b : M} (hb : size x = f b) :
    RegularOn f E s x := by
  by_contra hn
  have htan : ∀ p, Clean s p → ev f E p x = 0 → ev f E (D P k p) x = 0 := by
    intro p hp he
    by_contra hc
    exact hn (replace_regular f E P k hP hx hp he hc)
  obtain ⟨m,q,c,hq,he,hrep⟩ := masked_ideal s f E P k x hP htan
  let S : Set (Fin n → K) := {y | ∀ i, ev f E (q i) y = 0}
  have hlevel (y : Fin n → K) (hy : y ∈ S) : size y = f b := by
    have hclean : Clean s (sizePoly - C b) := by
      rw [Clean,map_sub,show prune s sizePoly = sizePoly from clean_size (M:=M) s,prune_C]
    have hz : ∀ z : Fin n → K, ev f E (sizePoly - C b) z = size z - f b := by
      intro z
      rw [← ev_size f E]
      simp [ev]
    exact sub_eq_zero.mp ((hz y).symm.trans (hrep y hy _ hclean (by rw [hz, hb,sub_self])))
  have hd : CompactData S := by
    refine ⟨?_,?_,fun _ => -(f b+1),fun _ => f b+1, fun y hy => size_box (hlevel y hy).le⟩
    · apply Defs.allIdx
      intro i
      exact defeq_term ha (ev_term f ha (q i) id) (Defs.const 0)
    · simp only [S,Set.ofPred_forall]
      exact isClosed_iInter fun i => isClosed_eq (ev_cont f E (exp_cont hE) _) continuous_const
  obtain ⟨a,ha',hmax⟩ := max_coord k ha dc hd ⟨x,hq⟩
  have hcur : a ∈ curve f E P k := fun i hi => hrep a ha' _ (hP i) (hx i hi)
  obtain ⟨z,hz,hgt⟩ := system_grows f P k ha dc hE hk q c he a ha' (hr a hcur)
  exact hgt.not_ge (hmax z hz)

end TarskiDC.Reg.Signed
#print axioms TarskiDC.Reg.Signed.slice_regular
#print axioms TarskiDC.Reg.Signed.level_regular
