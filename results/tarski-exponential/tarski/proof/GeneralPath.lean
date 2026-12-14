import GeneralLinear
import GeneralMinimum
import GeneralMask

/-!
A one-coordinate implicit graph together with the finite differential
system preserves the entire ideal of permitted relations. The implication
is conditional on the scalar calculus and implicit graph interfaces.
-/
noncomputable section
namespace TarskiDC.Reg
open FirstOrder FirstOrder.Language OMA.TarskiH3 MvPolynomial Filter
open scoped Topology

variable {M N : Type} [Field M] [Field N] [LinearOrder N] [IsOrderedRing N]
    [TopologicalSpace N] [OrderTopology N] [L.Structure N]
    (f : M →+* N) {n : ℕ}

/-- Implicit graph with only the kth target level varying. -/
def ImplicitLaw (d : N → N) : Prop :=
  ∀ (n : ℕ) (P : Fin n → Poly M n) (k : Fin n) (a : Fin n → N),
    P k = X (.inl k) → (jac f d P a).det ≠ 0 →
    ∃ γ : N → Fin n → N, γ 0 = a ∧ ContinuousAt γ 0 ∧
      (∀ i, Unary (fun t => γ t i)) ∧ ∀ᶠ t in 𝓝 (0:N), γ t k = a k + t ∧
        ∀ p, Deriv (fun s => ev f d p (γ s)) t (ev f d (D P k p) (γ t) / (jac f d P (γ t)).det)

theorem ev_path_def (ha : Agrees N) (γ : N → Fin n → N)
    (hγ : ∀ i, Unary (fun t => γ t i)) (p : Poly M n) :
    Unary (fun t => ev f E p (γ t)) := by
  have hp : (Set.univ : Set N).DefinableFun L (ev f E p) :=
    Set.TermDefinable.definable_tupleGraph _ _ (ev_term f ha p id)
  exact hp.comp (g := fun v : Fin 1 → N => γ (v 0)) hγ

omit [L.Structure N] in
theorem jac_cont {d : N → N} (hd : Continuous d) (P : Fin n → Poly M n) :
    Continuous fun x => (jac f d P x).det := by
  simp_rw [← ev_detPoly]
  exact ev_cont f d hd _

theorem preserve_path (ha : Agrees N) (dc : DC N) (hd : Continuous (E : N → N))
    (R : ScalarRules N) (s : Fin n → Bool) (P : Fin n → Poly M n) (k : Fin n)
    (a : Fin n → N) (hP : ∀ i, Clean s (P i)) (hreg : (jac f E P a).det ≠ 0)
    (htan : ∀ p, Clean s p → ev f E p a = 0 → ev f E (D P k p) a = 0)
    (γ : N → Fin n → N) (h0 : γ 0 = a) (hc : ContinuousAt γ 0)
    (hg : ∀ i, Unary (fun t => γ t i))
    (hder : ∀ᶠ t in 𝓝 (0:N), ∀ p, Deriv (fun u => ev f E p (γ u)) t
      (ev f E (D P k p) (γ t) / (jac f E P (γ t)).det)) :
    ∀ᶠ t in 𝓝 (0:N), ∀ p, Clean s p → ev f E p a = 0 → ev f E p (γ t) = 0 := by
  obtain ⟨m,q,c,hq,he,hrep⟩ := masked_ideal s f E P k a hP htan
  let u (i : Fin m) (t : N) := ev f E (q i) (γ t)
  let B (i j : Fin m) (t : N) := ev f E (c i j) (γ t) / (jac f E P (γ t)).det
  have hud : ∀ i, Unary (u i) := fun i => ev_path_def f ha γ hg (q i)
  have hu0 (i) : u i 0 = 0 := by rw [show u i 0 = ev f E (q i) (γ 0) from rfl, h0, hq]
  have hB (i j) : ContinuousAt (B i j) 0 :=
    ((ev_cont f E hd (c i j)).continuousAt.comp hc).div
      ((jac_cont f hd P).continuousAt.comp hc) (by simpa [h0] using hreg)
  have hu : ∀ᶠ t in 𝓝 (0:N), ∀ i, Deriv (u i) t (∑ j, B i j t * u j t) := by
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
  exact (linear_zero ha dc R u B hud hu0 hB hu).mono fun t ht => hrep (γ t) ht

end TarskiDC.Reg
#print axioms TarskiDC.Reg.preserve_path
