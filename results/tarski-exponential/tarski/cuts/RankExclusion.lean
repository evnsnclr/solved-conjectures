import RankSelection
import RankValues

/-!
The regular-root exclusion in two steps. An unbounded root gives a
family of infinitesimal exponential pairs and a family of elements with
independent values. Their total size exceeds the transcendence degree.
Applying the separate lower bound therefore proves boundedness.

For an embedding of the real field, the standard part condition is
automatic. For an arbitrary smaller field it is required only on
bounded integer combinations of active exponential inputs, and only
at unbounded roots.
-/
noncomputable section
namespace TarskiDC.Rank
open TarskiDC.Reg

def StandardForms (M : Type) [Field M] [LinearOrder M]
    {N : Type} [Field N] [LinearOrder N] [Algebra M N] {n : ℕ}
    (s : Fin n → Bool) (x : Fin n → N) : Prop :=
  ∀ (ι : Type) [Fintype ι] (b : ι → Fin n), (∀ i, s (b i) = true) →
    ∀ c : ι → ℤ, Hull M (lin (x ∘ b) c) →
      ∃ r : M, Tiny M (lin (x ∘ b) c - algebraMap M N r)

variable {M N : Type} [Field M] [LinearOrder M] [IsOrderedRing M]
    [Field N] [LinearOrder N] [IsOrderedRing N] [Algebra M N] {n : ℕ} {e : N → N}

/-- Both dimensions and their finite witnesses are obtained before
assuming any lower transcendence bound. -/
theorem escape_data (he : ExpLaws e) (e₀ : M → M)
    (he₀ : ∀ r, algebraMap M N (e₀ r) = e (algebraMap M N r))
    (s : Fin n → Bool) (P : Fin n → Poly M n) (x : Fin n → N)
    (hc : ∀ i, Clean s (P i))
    (hz : ∀ i, ev (algebraMap M N) e (P i) x = 0)
    (hreg : (jac (algebraMap M N) e P x).det ≠ 0)
    (hstd : StandardForms M s x) (hi : ∃ i, ¬ Hull M (x i)) :
    let K := generated M s e x
    ∃ (d m : ℕ) (a : Fin m → N) (t : Option (Fin d) → N),
      Algebra.trdeg M K ≤ (↑(d+m : ℕ) : Cardinal) ∧
      (∀ i, a i ∈ K) ∧ (∀ i, e (a i) ∈ K) ∧ (∀ i, Tiny M (a i)) ∧
      (∀ c : Fin m → ℤ, (∑ i, c i • a i) = 0 → ∀ i, c i = 0) ∧
      (∀ j, t j ∈ K) ∧ (∀ j, t j ≠ 0) ∧
      (∀ c : Option (Fin d) → ℤ, Hull M (∏ j, t j ^ c j) →
        Hull M (∏ j, t j ^ c j)⁻¹ → ∀ j, c j = 0) := by
  intro K
  obtain ⟨j, hj⟩ := hi
  obtain ⟨ι, _, b, hb, hind, hdeg⟩ := regular_selection he e₀ he₀ s P x hc hz hreg
  let y := x ∘ b
  have hy (i) : y i ∈ K := mem_generated M s e x (b i)
  have hey (i) : e (y i) ∈ K := exp_mem_generated M s e x (b i) (hb i)
  obtain ⟨d, m, v, u, hcard, hv, hu, hu'⟩ := split_inputs M y
  choose r hr using fun i => hstd ι b hb (u i) (hu i)
  let a (i : Fin m) := lin y (u i) - algebraMap M N (r i)
  have ha (i) : a i ∈ K := sub_mem (lin_mem K hy (u i)) (K.algebraMap_mem _)
  have hea (i) : e (a i) ∈ K := by
    unfold a
    rw [sub_eq_add_neg, he.add, he.inverse, ← he₀]
    exact mul_mem (exp_lin_mem he K hey (u i)) (inv_mem (K.algebraMap_mem _))
  obtain ⟨t, ht, ht', hti⟩ := extra_value he K (mem_generated M s e x j) hj
    (x := fun i => lin y (v i)) (fun i => lin_mem K hy (v i))
    (fun i => exp_lin_mem he K hey (v i)) hv
  exact ⟨d, m, a, t, by rw [hcard]; exact hdeg, ha, hea, hr,
    independent_shifts y hind u hu' r, ht, ht', hti⟩

theorem regular_bounded (lower : LowerBound M N e) (he : ExpLaws e)
    (hf : StrictMono (algebraMap M N)) (e₀ : M → M)
    (he₀ : ∀ r, algebraMap M N (e₀ r) = e (algebraMap M N r))
    (s : Fin n → Bool) (P : Fin n → Poly M n) (x : Fin n → N)
    (hc : ∀ i, Clean s (P i))
    (hz : ∀ i, ev (algebraMap M N) e (P i) x = 0)
    (hreg : (jac (algebraMap M N) e P x).det ≠ 0)
    (hstd : (∃ i, ¬ Hull M (x i)) → StandardForms M s x) :
    ∀ i, Hull M (x i) := by
  intro i
  by_contra hi
  obtain ⟨d, m, a, t, hdeg, ha, hea, hsmall, hind, ht, ht', hti⟩ :=
    escape_data he e₀ he₀ s P x hc hz hreg (hstd ⟨i, hi⟩) ⟨i, hi⟩
  let : Algebra.EssFiniteType M (generated M s e x) := finite_generated M s e x
  have hlow := lower he hf (generated M s e x) (Fin m) (Option (Fin d))
    a t ha hea hsmall hind ht ht' hti
  have h := Nat.cast_le.mp (hlow.trans hdeg)
  rw [Fintype.card_option, Fintype.card_fin, Fintype.card_fin] at h
  omega

end TarskiDC.Rank

#print axioms TarskiDC.Rank.escape_data
#print axioms TarskiDC.Rank.regular_bounded
