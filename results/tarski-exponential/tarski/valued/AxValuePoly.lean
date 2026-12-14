import AxRequest
import Mathlib.Algebra.Polynomial.RingDivision

/-! Gauss valuation calculation for an element with a new value. -/
namespace TarskiAx
open IntermediateField Polynomial

variable {C K Γ : Type} [Field C] [Field K] [Algebra C K]
  [LinearOrderedCommGroupWithZero Γ] {v : Valuation K Γ}
  {χ : Weight v} {S : Set K} {A : IntermediateField C K} {x : K}

private lemma distinct_sum {ι : Type*} {f : ι → K} {s : Finset ι}
    (hs : s.Nonempty) (h : ∀ i ∈ s, f i ≠ 0) (hd : Set.InjOn (fun i => v (f i)) s) :
    (∑ i ∈ s, f i) ≠ 0 ∧ ∀ i ∈ s, v (f i) ≤ v (∑ i ∈ s, f i) := by
  classical
  obtain ⟨j,hj,hm⟩ := Finset.exists_max_image s (fun i => v (f i)) hs
  have hv : v (∑ i ∈ s, f i) = v (f j) := by
    apply v.map_sum_eq_of_lt hj
    intro i hi
    obtain ⟨hi,hij⟩ := Finset.mem_sdiff.mp hi
    exact (hm i hi).lt_of_ne fun h => hij (Finset.mem_singleton.mpr (hd hi hj h))
  rw [hv]
  exact ⟨vne v (hv.trans_ne (vpos v (h j hj)).ne'), hm⟩

lemma Gets.sum {ι : Type*} {f : ι → K} {s : Finset ι}
    (g : ∀ i ∈ s, Gets C χ S (f i)) (h : ∀ i ∈ s, v (f i) ≤ v (∑ i ∈ s, f i)) :
    Gets C χ S (∑ i ∈ s, f i) := by
  have hg := Request.all s (fun i (d : Derivation C K K) => Good χ d (f i)) g
  refine hg.imp fun d hd hn => ?_
  rw [map_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact v.map_sum_lt' (vpos v hn) fun i hi => (hd i hi).err_lt hn (h i hi)

private lemma diff_terms {i j : ℕ} (hij : i < j)
    (hn : ∀ m, 0 < m → m ≤ j → ∀ a : A, v x ^ m ≠ v (a : K)) (hx : x ≠ 0)
    {a b : A} (hb : b ≠ 0) :
    v ((a : K) * x^i) ≠ v ((b : K) * x^j) := by
  intro h
  rw [map_mul, map_mul, map_pow, map_pow] at h
  apply hn (j-i) (Nat.sub_pos_of_lt hij) (Nat.sub_le ..) (a/b)
  rw [IntermediateField.coe_div, v.map_div]
  have hb' : v (b : K) ≠ 0 := (vpos v (by simpa using hb : (b : K) ≠ 0)).ne'
  apply (eq_div_iff hb').mpr
  apply mul_right_cancel₀ (pow_ne_zero i (vpos v hx).ne')
  rw [h, mul_comm _ (v (b : K)), mul_assoc, ← pow_add, Nat.sub_add_cancel hij.le]

lemma new_value_poly (hx : x ≠ 0) {p : A[X]} (hp : p ≠ 0)
    (hn : ∀ m, 0 < m → m ≤ p.natDegree → ∀ a : A, v x ^ m ≠ v (a : K)) :
    aeval x p ≠ 0 ∧ ((A : Set K) ⊆ S → Gets C χ S x → Gets C χ S (aeval x p)) := by
  let f (i : ℕ) := (p.coeff i : K) * x ^ i
  have hs : p.support.Nonempty := ⟨p.natDegree, natDegree_mem_support_of_nonzero hp⟩
  have hm (i) (hi : i ∈ p.support) : f i ≠ 0 :=
    mul_ne_zero (by simpa using mem_support_iff.mp hi : (p.coeff i : K) ≠ 0)
      (pow_ne_zero i hx)
  have hd : Set.InjOn (fun i => v (f i)) p.support := by
    intro i hi j hj he
    rcases lt_trichotomy i j with hl|hl|hl
    · exact False.elim (diff_terms hl
        (fun m hm hm' => hn m hm (hm'.trans (le_natDegree_of_mem_supp _ hj)))
        hx (mem_support_iff.mp hj) he)
    · exact hl
    exact False.elim (diff_terms hl
      (fun m hm hm' => hn m hm (hm'.trans (le_natDegree_of_mem_supp _ hi)))
      hx (mem_support_iff.mp hi) he.symm)
  obtain ⟨hsum,hle⟩ := distinct_sum hs hm hd
  rw [aeval_def, eval₂_eq_sum, sum_def]
  refine ⟨hsum, fun hS hg => Gets.sum (f := f) ?_ hle⟩
  exact fun i _ => (Gets.mem (hS (p.coeff i).property)).mul (hg.pow i)

lemma SaturatedEuler.torsion (h : SaturatedEuler χ A)
    {n : ℕ} (hn : 0 < n) (hx : x ≠ 0)
    (ha : x^n ∈ A) (hg : Gets C χ (A : Set K) x)
    (hmin : ∀ m, 0 < m → m < n → ∀ a : A, v x ^ m ≠ v (a : K)) :
    x ∈ A := by
  let a : A := ⟨x^n,ha⟩
  let q : A[X] := X^n - Polynomial.C a
  have hq : q.natDegree = n := natDegree_X_pow_sub_C ..
  have h1 : q ≠ 1 := by
    intro e
    rw [e, natDegree_one] at hq
    exact hn.ne hq
  have hr : aeval x q = 0 := by
    rw [show q = _ from rfl, map_sub, map_pow, aeval_X, aeval_C]
    exact sub_self _
  apply h.by_poly h.base
  intro p
  rw [← aeval_modByMonic_eq_self_of_root hr]
  have hd := natDegree_modByMonic_lt p (monic_X_pow_sub_C a hn.ne') h1
  rcases eq_or_ne (p %ₘ q) 0 with e|e
  · rw [e, map_zero]
    exact Request.pure (fun _ => Good.zero)
  apply (new_value_poly hx e ?_).2 (Set.Subset.refl _) hg
  intro m hm hm'
  exact hmin _ hm (hm'.trans_lt (hd.trans_eq hq))

end TarskiAx
