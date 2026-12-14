import WitnessJacobian
import Concat

/-!
# Real regular witnesses in arbitrary neighborhoods

For a real tuple, every neighborhood contains a rational Khovanskii tuple of
the same length preserving all vanishing rational polynomial relations in the
coordinates and exponentials. We build an invertible system with successively
more rows vanishing. At each stage, either a row can be replaced immediately
or its cofactor field preserves the whole vanishing ideal. In the latter case
the old row takes a rational value nearby along the flow. Subtract that value.

This is for the unrestricted real exponential. See Berarducci–Gallinaro,
arXiv:2603.08365v3, Proposition 7.5 and Lemma 7.6 for related regular-witness
arguments with restricted exponentials and general definably complete fields,
and A. J. Wilkie, JAMS 9 (1996), Theorem 5.1 for the vanishing-ideal method.
-/

noncomputable section
namespace TarskiLift
open MvPolynomial Filter
open scoped Topology
variable {n : ℕ}
namespace Witness

theorem move_to_rational (x : Fin n → ℝ) (P : Equations n n) (k : Fin n)
    (hreg : (jac P x).det ≠ 0) (htan : ∀ p : Poly n, ev p x = 0 → ev (D P k p) x = 0)
    {s : Set (Fin n → ℝ)} (hs : s ∈ 𝓝 x) :
    ∃ y ∈ s, (jac P y).det ≠ 0 ∧ (∀ p, ev p x = 0 → ev p y = 0) ∧
      ∃ q : ℚ, ev (P k) y = (q : ℝ) := by
  have hF : ContDiff ℝ 1 (field P k) :=
    contDiff_pi.mpr fun i ↦ smooth (D P k (X (.inl i)))
  obtain ⟨γ,h0,hγ⟩ :=
    preserving_curve x (field P k) hF (D P k) (deriv_along_field P k) htan
  have hcont := hγ.self_of_nhds.1.continuousAt
  let f := fun t ↦ ev (P k) (γ t)
  let f' := fun t ↦ ev (D P k (P k)) (γ t)
  have hf : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt f (f' t) t :=
    hγ.mono fun t ht ↦ deriv_along_field P k (P k) γ t ht.1
  have hc : ContinuousAt f' 0 :=
    (smooth (D P k (P k))).continuous.continuousAt.comp hcont
  have hd := hasStrictDerivAt_of_hasDerivAt_of_continuousAt hf hc
  have hn : f' 0 ≠ 0 := by
    unfold f' D
    rw [h0, Function.update_eq_self, ev_detPoly]
    exact hreg
  let U := {t | γ t ∈ s ∧ (jac P (γ t)).det ≠ 0 ∧
    ∀ p : Poly n, ev p x = 0 → ev p (γ t) = 0}
  have hU : U ∈ 𝓝 (0 : ℝ) := by
    have h₁ := hcont.eventually (show ∀ᶠ y in 𝓝 (γ 0), y ∈ s from by rw [h0]; exact hs)
    have h₂ : ∀ᶠ t in 𝓝 (0 : ℝ), ev (detPoly P) (γ t) ≠ 0 :=
      ((smooth (detPoly P)).continuous.continuousAt.comp hcont).eventually
        (eventually_ne_nhds (by rw [Function.comp_apply, h0, ev_detPoly]; exact hreg))
    filter_upwards [h₁,h₂,hγ] with t ht1 ht2 ht
    exact ⟨ht1,by rwa [ev_detPoly] at ht2,ht.2⟩
  have him : f '' U ∈ 𝓝 (f 0) := by
    rw [← hd.map_nhds_eq hn]
    exact image_mem_map hU
  obtain ⟨q,t,ht,he⟩ := Rat.denseRange_cast.mem_nhds him
  exact ⟨γ t,ht.1,ht.2.1,ht.2.2,q,he⟩

theorem extend_one (x : Fin n → ℝ) (P : Equations n n) (k : Fin n)
    (hreg : (jac P x).det ≠ 0) {s : Set (Fin n → ℝ)} (hs : s ∈ 𝓝 x) :
    ∃ y ∈ s, (∀ p, ev p x = 0 → ev p y = 0) ∧ ∃ p : Poly n, ev p y = 0 ∧
      (jac (Function.update P k p) y).det ≠ 0 := by
  by_cases ht : ∀ p : Poly n, ev p x = 0 → ev (D P k p) x = 0
  · obtain ⟨y,hy,hr,hrel,q,hq⟩ := move_to_rational x P k hreg ht hs
    refine ⟨y,hy,hrel,P k - C q,?_,?_⟩
    · unfold ev at hq ⊢
      simp [hq]
    · have hg : grad (P k - C q) y = jac P y k := by
        rw [jac_row]
        funext j
        simp [grad,ev]
      rw [jac_replace,hg,Matrix.updateRow_eq_self]
      exact hr
  · push Not at ht
    obtain ⟨p,hp,hp'⟩ := ht
    refine ⟨x,mem_of_mem_nhds hs,fun _ h ↦ h,p,hp,?_⟩
    rwa [D,ev_detPoly] at hp'

end Witness

open Witness

/-- Approximation by regular tuples preserving every rational polynomial zero. -/
theorem exists_regular_near (a : Fin n → ℝ) {s : Set (Fin n → ℝ)} (hs : s ∈ 𝓝 a) :
    ∃ x ∈ s, RegularTuple x ∧ ∀ p : MvPolynomial (Coordinates n n) ℚ,
      aeval (graph Real.exp id a) p = 0 → aeval (graph Real.exp id x) p = 0 := by
  have aux (S : Finset (Fin n)) :
      ∃ x ∈ interior s, (∀ p, ev p a = 0 → ev p x = 0) ∧
        ∃ P : Equations n n, (jac P x).det ≠ 0 ∧ ∀ i ∈ S, ev (P i) x = 0 := by
    induction S using Finset.induction_on with
    | empty =>
      let P : Equations n n := fun i ↦ X (.inl i)
      have hJ : jac P a = 1 := by
        ext i j
        rw [jac_row]
        simp [P,grad_coord,Pi.single_apply,Matrix.one_apply,eq_comm]
      exact ⟨a,mem_interior_iff_mem_nhds.mpr hs,fun _ h ↦ h,P,by simp [hJ],by simp⟩
    | @insert k S hk ih =>
      obtain ⟨x,hx,hx',P,hreg,hP⟩ := ih
      obtain ⟨y,hy,hrel,p,hp,hp'⟩ :=
        extend_one x P k hreg (isOpen_interior.mem_nhds hx)
      refine ⟨y,hy,fun p h ↦ hrel _ (hx' p h),Function.update P k p,hp',?_⟩
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl|hi
      · rw [Function.update_self]
        exact hp
      · rw [Function.update_of_ne (show i ≠ k from fun he ↦ hk (he ▸ hi))]
        exact hrel _ (hP i hi)
  obtain ⟨x,hx,hrel,P,hreg,hP⟩ := aux Finset.univ
  exact ⟨x,interior_subset hx,⟨P,fun i ↦ hP i (Finset.mem_univ i),hreg⟩,hrel⟩

/-- In particular all signs in any finite list can be preserved. -/
theorem finite_witness (a : Fin n → ℝ) (S : Finset (MvPolynomial (Coordinates n n) ℚ)) :
    ∃ x, RegularTuple x ∧ ∀ p ∈ S,
      (aeval (graph Real.exp id x) p = 0 ↔ aeval (graph Real.exp id a) p = 0) ∧
      (aeval (graph Real.exp id x) p ≤ 0 ↔ aeval (graph Real.exp id a) p ≤ 0) := by
  have hopen (p : Poly n) : ∀ᶠ x in 𝓝 a,
      (ev p a < 0 → ev p x < 0) ∧ (0 < ev p a → 0 < ev p x) := by
    have hc : ContinuousAt (ev p) a := (smooth p).continuous.continuousAt
    exact ((eventually_all).mpr fun h ↦ hc.eventually (gt_mem_nhds h)).and
      ((eventually_all).mpr fun h ↦ hc.eventually (lt_mem_nhds h))
  have hS : ∀ᶠ x in 𝓝 a, ∀ p ∈ S,
      (ev p a < 0 → ev p x < 0) ∧ (0 < ev p a → 0 < ev p x) :=
    (eventually_all_finite S.finite_toSet).mpr (fun p _ ↦ hopen p)
  obtain ⟨x,hx,hreg,hrel⟩ := exists_regular_near a hS
  refine ⟨x,hreg,fun p hp ↦ ?_⟩
  change (ev p x = 0 ↔ ev p a = 0) ∧ (ev p x ≤ 0 ↔ ev p a ≤ 0)
  rcases lt_trichotomy (ev p a) 0 with h|h|h
  · exact ⟨iff_of_false ((hx p hp).1 h).ne h.ne,iff_of_true ((hx p hp).1 h).le h.le⟩
  · have h' : ev p x = 0 := hrel p h
    simp [h,h']
  · exact ⟨iff_of_false ((hx p hp).2 h).ne' h.ne',iff_of_false ((hx p hp).2 h).not_ge h.not_ge⟩

#print axioms TarskiLift.finite_witness
#print axioms TarskiLift.exists_regular_near
end TarskiLift
