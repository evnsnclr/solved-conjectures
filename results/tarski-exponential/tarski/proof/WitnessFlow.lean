import RegularReal

/-!
# Rational exponential-polynomial equations along a local flow

A vector field inducing a derivation that preserves the polynomial vanishing
ideal at a real point preserves all those equations for short times. No
uniform analytic continuation is needed. Finite generation reduces the
equations to a homogeneous linear differential system, solved by zero.
Compare Berarducci–Gallinaro, arXiv:2603.08365v3, Proposition 7.5 and Lemma 7.6
for a route via regular components over general definably complete fields.
-/

noncomputable section
namespace TarskiLift.Witness
open MvPolynomial Filter
open scoped Topology
variable {n : ℕ}

abbrev Poly (n : ℕ) := MvPolynomial (Coordinates n n) ℚ

def ev (p : Poly n) (x : Fin n → ℝ) : ℝ := aeval (graph Real.exp id x) p

theorem smooth (p : Poly n) : ContDiff ℝ 1 (ev p) := by
  unfold ev
  induction p using MvPolynomial.induction_on with
  | C r =>
    simp only [aeval_C]
    exact contDiff_const
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, aeval_X]
    apply hp.mul
    cases i <;> simp only [graph, Sum.elim_inl, Sum.elim_inr, Function.comp_apply, id_eq] <;>
      fun_prop

/-- A local uniqueness criterion for two paths satisfying one autonomous
differential equation, applied below to a pair of coupled systems. -/
theorem path_unique {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℝ → E} {H : E → E} (hH : ContDiff ℝ 1 H)
    (hf : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt f (H (f t)) t)
    (hg : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt g (H (g t)) t) (he : f 0 = g 0) :
    f =ᶠ[𝓝 (0 : ℝ)] g := by
  obtain ⟨k,U,hU,hl⟩ := (hH.contDiffAt (x := f 0)).exists_lipschitzOnWith
  have hfU : ∀ᶠ t in 𝓝 (0 : ℝ), f t ∈ U :=
    hf.self_of_nhds.continuousAt.eventually hU
  have hgU : ∀ᶠ t in 𝓝 (0 : ℝ), g t ∈ U :=
    hg.self_of_nhds.continuousAt.eventually (he ▸ hU)
  exact ODE_solution_unique_of_eventually (v := fun _ ↦ H) (s := fun _ ↦ U)
    (Eventually.of_forall fun _ ↦ hl) (hf.and hfU) (hg.and hgU) he

/-- Tangency to every rational equation at the initial point suffices. -/
theorem preserving_curve (x : Fin n → ℝ) (F : (Fin n → ℝ) → Fin n → ℝ)
    (hF : ContDiff ℝ 1 F) (D : Poly n → Poly n)
    (hd : ∀ (p : Poly n) (γ : ℝ → Fin n → ℝ) (t : ℝ), HasDerivAt γ (F (γ t)) t →
      HasDerivAt (fun s ↦ ev p (γ s)) (ev (D p) (γ t)) t)
    (htan : ∀ p : Poly n, ev p x = 0 → ev (D p) x = 0) :
    ∃ γ : ℝ → Fin n → ℝ, γ 0 = x ∧ ∀ᶠ t in 𝓝 (0 : ℝ),
      HasDerivAt γ (F (γ t)) t ∧ ∀ p : Poly n, ev p x = 0 → ev p (γ t) = 0 := by
  let I : Ideal (Poly n) := RingHom.ker (aeval (graph Real.exp id x)).toRingHom
  have hI (p : Poly n) : p ∈ I ↔ ev p x = 0 := Iff.rfl
  obtain ⟨m,q,hq⟩ := Submodule.fg_iff_exists_fin_generating_family.mp I.fg_of_isNoetherianRing
  have qzero (i) : ev (q i) x = 0 := by
    rw [← hI, ← hq]
    exact Submodule.subset_span (Set.mem_range_self i)
  have repr (p : Poly n) (hp : ev p x = 0) : ∃ c : Fin m → Poly n, ∑ j, c j * q j = p := by
    rw [← hI, ← hq] at hp
    exact (Submodule.mem_span_range_iff_exists_fun _).mp hp
  choose c hc using fun i ↦ repr (D (q i)) (htan _ (qzero i))
  obtain ⟨γ,h0,ε,hε,hflow⟩ :=
    (hF.contDiffAt (x := x)).exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ 0
  have hγ : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt γ (F (γ t)) t :=
    mem_of_superset (Ioo_mem_nhds (by linarith : (0 : ℝ) - ε < 0)
      (by linarith : (0 : ℝ) < 0 + ε)) hflow
  let H : (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ) × (Fin m → ℝ) :=
    fun z ↦ (F z.1, fun i ↦ ∑ j, ev (c i j) z.1 * z.2 j)
  have hH : ContDiff ℝ 1 H := by
    have hsm := fun i j ↦ smooth (c i j)
    unfold H
    fun_prop
  let u := fun t i ↦ ev (q i) (γ t)
  let f := fun t ↦ (γ t,u t)
  let g := fun t ↦ (γ t,(0 : Fin m → ℝ))
  have hf : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt f (H (f t)) t := by
    filter_upwards [hγ] with t ht
    apply ht.prodMk
    apply hasDerivAt_pi.mpr
    intro i
    have h := hd (q i) γ t ht
    rw [← hc i] at h
    simp only [ev, map_sum, map_mul] at h
    exact h
  have hg : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt g (H (g t)) t := by
    filter_upwards [hγ] with t ht
    apply ht.prodMk
    apply hasDerivAt_pi.mpr
    intro i
    simp only [g, Pi.zero_apply, mul_zero, Finset.sum_const_zero]
    exact hasDerivAt_const _ _
  have he : f 0 = g 0 := by
    refine Prod.ext rfl ?_
    funext i
    change ev (q i) (γ 0) = 0
    rw [h0,qzero]
  refine ⟨γ,h0,?_⟩
  filter_upwards [hγ, path_unique hH hf hg he] with t ht het
  refine ⟨ht,fun p hp ↦ ?_⟩
  have hu (i) : ev (q i) (γ t) = 0 := congrFun (congrArg Prod.snd het) i
  obtain ⟨d,hd'⟩ := repr p hp
  rw [← hd']
  unfold ev at hu ⊢
  simp [map_sum,hu]

end TarskiLift.Witness
