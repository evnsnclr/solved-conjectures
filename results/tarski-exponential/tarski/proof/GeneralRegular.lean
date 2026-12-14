import GeneralCritical
import GeneralPath

/-!
Pass from partially vanishing regular systems to fully vanishing regular
systems over a subfield. We optimize on the current regular locus and try
one further row replacement. If all admissible replacements were singular,
the vanishing ideal would be invariant along the implicit graph. This
forces the objective to be locally constant, contradicting minimality of
the free coordinate among minimizers. Iteration avoids choosing a rank
stratification. Compare Wilkie (1996), Theorem 5.1, and Berarducci–Gallinaro
arXiv:2603.08365v3, Proposition 7.5 and Lemma 7.6.
-/
noncomputable section
namespace TarskiDC.Reg
open FirstOrder FirstOrder.Language OMA.TarskiH3 MvPolynomial Filter
open scoped Topology
variable {M N : Type} [Field M] [Field N] {n : ℕ}

def critical (P : Fin n → Poly M n) (k : Fin n) :=
  D P k (numPoly P) * denPoly P - numPoly P * D P k (denPoly P)

theorem clean_critical {s : Fin n → Bool} {P : Fin n → Poly M n}
    (hP : ∀ i, Clean s (P i)) (k : Fin n) : Clean s (critical P k) := by
  have hden : Clean s (denPoly P) := by
    unfold Clean denPoly
    rw [map_pow, show prune s (detPoly P) = detPoly P from clean_det s hP]
  have hnum : Clean s (numPoly P) := by
    unfold Clean numPoly
    simp only [map_add, map_one, map_mul, map_sum, map_pow, prune_X,
      show prune s (denPoly P) = denPoly P from hden]
  have hv := clean_D s hP k hden
  have hu := clean_D s hP k hnum
  unfold Clean at hnum hden hv hu ⊢
  rw [critical, map_sub, map_mul, map_mul, hu, hden, hnum, hv]

theorem ev_critical (f : M →+* N) (d : N → N) (P : Fin n → Poly M n)
    (k : Fin n) (x : Fin n → N) :
    ev f d (critical P k) x / (jac f d P x).det =
      ev f d (D P k (numPoly P)) x / (jac f d P x).det * ev f d (denPoly P) x -
      ev f d (numPoly P) x * (ev f d (D P k (denPoly P)) x / (jac f d P x).det) := by
  simp only [critical, ev, eval₂_sub, eval₂_mul]
  ring

variable [LinearOrder N] [IsOrderedRing N] [TopologicalSpace N] [OrderTopology N]
    [L.Structure N] (f : M →+* N) (ha : Agrees N) (dc : DC N)
    (hd : Continuous (E : N → N)) (R : ScalarRules N)

include ha dc hd R in
theorem weight_constant (s : Fin n → Bool) (P : Fin n → Poly M n) (k : Fin n)
    (a : Fin n → N) (hP : ∀ i, Clean s (P i)) (hreg : (jac f E P a).det ≠ 0)
    (γ : N → Fin n → N) (h0 : γ 0 = a) (hc : ContinuousAt γ 0)
    (hg : ∀ i, Unary (fun t => γ t i))
    (hder : ∀ᶠ t in 𝓝 (0:N), ∀ p, Deriv (fun u => ev f E p (γ u)) t
      (ev f E (D P k p) (γ t) / (jac f E P (γ t)).det))
    (hkeep : ∀ᶠ t in 𝓝 (0:N), ∀ p, Clean s p → ev f E p a = 0 → ev f E p (γ t) = 0)
    (hmin : ∀ᶠ t in 𝓝 (0:N), weight f E P a ≤ weight f E P (γ t)) :
    ∀ᶠ t in 𝓝 (0:N), weight f E P (γ t) = weight f E P a := by
  let g := fun t => ev f E (numPoly P) (γ t)
  let h := fun t => ev f E (denPoly P) (γ t)
  let dg := fun t => ev f E (D P k (numPoly P)) (γ t) / (jac f E P (γ t)).det
  let dh := fun t => ev f E (D P k (denPoly P)) (γ t) / (jac f E P (γ t)).det
  have hp : 0 < h 0 := by unfold h; rw [h0, ev_den]; exact sq_pos_of_ne_zero hreg
  have hdv : ∀ᶠ t in 𝓝 (0:N), Deriv g t (dg t) ∧ Deriv h t (dh t) :=
    hder.mono fun _ ht => ⟨ht _, ht _⟩
  have hm : ∀ᶠ t in 𝓝 (0:N), g 0 / h 0 ≤ g t / h t := by
    simpa only [g,h,h0,weight] using hmin
  have hw := ratio_critical R hdv.self_of_nhds.1 hdv.self_of_nhds.2 hp hm
  have he : ev f E (critical P k) a = 0 := by
    have hz : ev f E (critical P k) a / (jac f E P a).det = 0 := by
      rw [ev_critical]
      simpa only [g,h,dg,dh,h0] using hw
    exact (div_eq_zero_iff.mp hz).resolve_right hreg
  have hwe : ∀ᶠ t in 𝓝 (0:N), dg t * h t - g t * dh t = 0 := by
    filter_upwards [hkeep] with t ht
    unfold dg dh g h
    rw [← ev_critical, ht _ (clean_critical hP k) he, zero_div]
  have hdcont : ContinuousAt dh 0 :=
    ((ev_cont f E hd _).continuousAt.comp hc).div
      ((jac_cont f hd P).continuousAt.comp hc) (by simpa [h0] using hreg)
  have hflat := ratio_flat ha dc R (ev_path_def f ha γ hg (numPoly P))
    (ev_path_def f ha γ hg (denPoly P)) dg dh hp hdcont hdv hwe
  simpa only [g,h,h0,weight] using hflat

variable (implG : ImplicitLaw f E)

include ha dc hd R implG in
theorem next_row (s : Fin n → Bool) (S : Finset (Poly M n)) (P : Fin n → Poly M n)
    (k : Fin n) (x : Fin n → N) (hS : ∀ p ∈ S, Clean s p)
    (hP : ∀ i, Clean s (P i)) (hk : P k = X (.inl k)) (hx : good f E S P x) :
    ∃ a, good f E S P a ∧ ∃ p, Clean s p ∧ ev f E p a = 0 ∧
      (jac f E (Function.update P k p) a).det ≠ 0 := by
  obtain ⟨a,hga,hmin,htie⟩ := best f S P ha dc hd k x hx
  refine ⟨a,hga,?_⟩
  by_contra! hn
  have ht : ∀ p, Clean s p → ev f E p a = 0 → ev f E (D P k p) a = 0 := by
    intro p hp he
    rw [D,ev_detPoly]
    exact hn p hp he
  obtain ⟨γ,h0,hc,hg,hder⟩ := implG n P k a hk hga.2
  have hD := hder.mono fun _ ht' => ht'.2
  have hkeep := preserve_path f ha dc hd R s P k a hP hga.2 ht γ h0 hc hg hD
  have hreg : ∀ᶠ t in 𝓝 (0:N), (jac f E P (γ t)).det ≠ 0 :=
    ((jac_cont f hd P).continuousAt.comp hc).eventually
      (eventually_ne_nhds (by simpa [h0] using hga.2))
  have hgood : ∀ᶠ t in 𝓝 (0:N), good f E S P (γ t) := by
    filter_upwards [hkeep,hreg] with t ht' hr
    exact ⟨fun p hp => ht' _ (hS p hp) (hga.1 p hp),hr⟩
  have hconst := weight_constant f ha dc hd R s P k a hP hga.2 γ h0 hc hg hD hkeep
    (hgood.mono fun _ hy => hmin _ hy)
  have hle : ∀ᶠ t in 𝓝 (0:N), 0 ≤ t := by
    filter_upwards [hconst,hgood,hder] with t hw hy hd'
    have h := htie _ hy hw
    rw [hd'.1] at h
    linarith only [h]
  have hle' : ∀ᶠ t in 𝓝[<] (0:N), 0 ≤ t := hle.filter_mono nhdsWithin_le_nhds
  obtain ⟨t, ht', hlt⟩ := (hle'.and self_mem_nhdsWithin).exists
  exact (not_lt_of_ge ht') hlt

end TarskiDC.Reg
#print axioms TarskiDC.Reg.next_row
