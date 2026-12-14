import SignedPair

/-!
On a projected regular curve an exceptional point which is not a regular
root over the coefficient field gives a closed invariant set. The
coordinate path and differential ideal are the ones used for regular
witnesses in GeneralPath and for sphere sections in SignedLevel.
-/
noncomputable section
namespace TarskiDC.Reg.Signed
open FirstOrder FirstOrder.Language OMA.TarskiH3 Filter MvPolynomial
open scoped Topology
variable {M K : Type} [Field M] [Field K] {n : ℕ}
    (f : M →+* K) (P : Fin n → Poly M n) (k : Fin n)

def radial (P : Fin n → Poly M n) (k : Fin n) : Poly M n := D P k sizePoly

variable [L.Structure K] [LinearOrder K] [IsOrderedRing K] [TopologicalSpace K] [OrderTopology K]

/-- A local path in S whose kth coordinate varies freely. -/
def PathIn (S : Set (Fin n → K)) (x : Fin n → K) : Prop :=
  ∃ γ : K → Fin n → K, γ 0 = x ∧ ContinuousAt γ 0 ∧ (∀ i, Unary (fun t => γ t i)) ∧
    ∀ᶠ t in 𝓝 (0 : K), γ t ∈ S ∧ γ t k = x k + t ∧
      Deriv (fun u => size (γ u)) t
        (ev f E (radial P k) (γ t) / (jac f E P (γ t)).det)

theorem system_path (ha : Agrees K) (dc : DC K) (hE : ExpLaws (E : K → K))
    (hk : P k = X (.inl k)) {m : ℕ} (q : Fin m → Poly M n) (c : Fin m → Fin m → Poly M n)
    (he : ∀ i x, ev f E (D P k (q i)) x = ∑ j, ev f E (c i j) x * ev f E (q j) x)
    (a : Fin n → K) (hq : ∀ i, ev f E (q i) a = 0) (hreg : (jac f E P a).det ≠ 0) :
    PathIn f P k {x | ∀ i, ev f E (q i) x = 0} a := by
  obtain ⟨γ,h0,hc,hg,hpath⟩ := implicit_curve f ha dc hE n P k a hk hreg
  let u (i : Fin m) (t : K) := ev f E (q i) (γ t)
  let B (i j : Fin m) (t : K) := ev f E (c i j) (γ t) / (jac f E P (γ t)).det
  have hud : ∀ i, Unary (u i) := fun i => ev_path_def f ha γ hg (q i)
  have hu0 (i) : u i 0 = 0 := by rw [show u i 0 = ev f E (q i) (γ 0) from rfl, h0, hq]
  have hB (i j) : ContinuousAt (B i j) 0 :=
    ((ev_cont f E (exp_cont hE) _).continuousAt.comp hc).div
      ((jac_cont f (exp_cont hE) P).continuousAt.comp hc) (by simpa [h0] using hreg)
  have hu : ∀ᶠ t in 𝓝 (0 : K), ∀ i, Deriv (u i) t (∑ j, B i j t * u j t) := by
    filter_upwards [hpath] with t ht
    intro i
    have h := ht.2 (q i)
    rw [he, Finset.sum_div] at h
    have e : (∑ j, B i j t * u j t) =
        ∑ j, (ev f E (c i j) (γ t) * ev f E (q j) (γ t)) / (jac f E P (γ t)).det := by
      apply Finset.sum_congr rfl
      intro j _
      unfold B u
      ring
    rw [e]
    exact h
  refine ⟨γ,h0,hc,hg,?_⟩
  filter_upwards [linear_zero ha dc (ScalarRules.ofDC ha dc) u B hud hu0 hB hu, hpath] with t ht hp
  refine ⟨ht, hp.1, ?_⟩
  simpa only [ev_size, radial] using hp.2 (sizePoly : Poly M n)

theorem invariant_locus (ha : Agrees K) (dc : DC K) (hE : ExpLaws (E : K → K))
    {s : Fin n → Bool} (hP : ∀ i, Clean s (P i)) (hk : P k = X (.inl k))
    (hr : ∀ y ∈ curve f E P k, (jac f E P y).det ≠ 0)
    {x : Fin n → K} (hx : x ∈ curve f E P k) (hn : ¬ RegularOn f E s x) :
    ∃ S : Set (Fin n → K), x ∈ S ∧ (Set.univ : Set K).Definable L S ∧ IsClosed S ∧
      S ⊆ curve f E P k ∧ (∀ a ∈ S, PathIn f P k S a) ∧
      ∀ a ∈ S, ∀ p, Clean s p → ev f E p x = 0 → ev f E p a = 0 := by
  have htan : ∀ p, Clean s p → ev f E p x = 0 → ev f E (D P k p) x = 0 := by
    intro p hp he
    by_contra hc
    exact hn (replace_regular f E P k hP hx hp he hc)
  obtain ⟨m,q,c,hq,he,hrep⟩ := masked_ideal s f E P k x hP htan
  let S : Set (Fin n → K) := {y | ∀ i, ev f E (q i) y = 0}
  have hs : S ⊆ curve f E P k := fun y hy i hi => hrep y hy _ (hP i) (hx i hi)
  refine ⟨S, hq, ?_, ?_, hs, ?_, hrep⟩
  · apply Defs.allIdx
    intro i
    exact defeq_term ha (ev_term f ha (q i) id) (Defs.const 0)
  · simp only [S, Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_eq (ev_cont f E (exp_cont hE) _) continuous_const
  · intro a h
    exact system_path f P k ha dc hE hk q c he a h (hr a (hs h))

end TarskiDC.Reg.Signed
#print axioms TarskiDC.Reg.Signed.invariant_locus
