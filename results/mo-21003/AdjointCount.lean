import Descent
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Nat.Choose.Sum

/-!
# Counting plane adjoints

For each total degree i there are i+1 monomials. The degree bound d−3
therefore gives (d−1 choose 2) variables. Rank-nullity leaves at least two
independent solutions when the imposed linear conditions have sufficiently
small target. This lemma makes no assumption about which conditions suffice
for regularity of differential forms.
-/

open MvPolynomial Module

namespace MO21003
noncomputable section

private theorem sum_pair (u : Fin 2 →₀ ℕ) :
    (u.sum fun _ e => e) = u 0 + u 1 := by
  rw [Finsupp.sum_fintype, Fin.sum_univ_two]
  intro
  rfl

private abbrev Rows (n : ℕ) := Σ i : Fin (n+1), Fin (i.val+1)
private def exponents (n : ℕ) : Set (Fin 2 →₀ ℕ) :=
  {u | (u.sum fun _ e => e) ≤ n}

private def rowsEquiv (n : ℕ) : Rows n ≃ exponents n := by
  let f (u : Rows n) : Fin 2 →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm ![u.2.val, u.1.val - u.2.val]
  have h0 (u : Rows n) : f u 0 = u.2.val := by simp [f]
  have h1 (u : Rows n) : f u 1 = u.1.val - u.2.val := by simp [f]
  have hm (u : Rows n) : f u ∈ exponents n := by
    change ((f u).sum fun _ e => e) ≤ n
    rw [sum_pair, h0, h1]
    omega
  apply Equiv.ofBijective (fun u => ⟨f u,hm u⟩)
  constructor
  · rintro ⟨i,j⟩ ⟨k,l⟩ h
    have he : f ⟨i,j⟩ = f ⟨k,l⟩ := congrArg Subtype.val h
    have hfst := congrArg (fun u : Fin 2 →₀ ℕ => u 0) he
    have hsnd := congrArg (fun u : Fin 2 →₀ ℕ => u 1) he
    simp only [h0,h1] at hfst hsnd
    have : i = k := Fin.ext (by omega)
    subst k
    exact congrArg (Sigma.mk i) (Fin.ext hfst)
  · rintro ⟨u,hu⟩
    change (u.sum fun _ e => e) ≤ n at hu
    rw [sum_pair] at hu
    refine ⟨⟨⟨u 0 + u 1, by omega⟩, ⟨u 0, by change u 0 < u 0 + u 1 + 1; omega⟩⟩, Subtype.ext ?_⟩
    apply Finsupp.ext
    intro i
    fin_cases i <;> simp [f]

theorem finrank_plane_polynomials (n : ℕ) :
    finrank ℚ (restrictTotalDegree (Fin 2) ℚ n) = (n+2).choose 2 := by
  let := Fintype.ofEquiv (Rows n) (rowsEquiv n)
  have h := Module.finrank_eq_card_basis (basisRestrictSupport ℚ (exponents n))
  rw [← Fintype.card_congr (rowsEquiv n)] at h
  refine h.trans ?_
  unfold Rows
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range fun i => i+1]
  simpa using Nat.sum_range_add_choose n 1

theorem adjoint_count {V : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    (f : Binary) (hd : 3 ≤ f.totalDegree) (L : Binary →ₗ[ℚ] V)
    (h : finrank ℚ V + 2 ≤ (f.totalDegree - 1).choose 2) :
    ∃ p q : Binary, p.totalDegree < f.totalDegree ∧ q.totalDegree < f.totalDegree ∧
      p ≠ 0 ∧ (∀ c : ℚ, q ≠ C c * p) ∧ L p = 0 ∧ L q = 0 ∧
      p.totalDegree ≤ f.totalDegree - 3 ∧ q.totalDegree ≤ f.totalDegree - 3 := by
  let A := restrictTotalDegree (Fin 2) ℚ (f.totalDegree - 3)
  let T := L.domRestrict A
  have he : finrank ℚ A = (f.totalDegree - 1).choose 2 := by
    unfold A
    rw [finrank_plane_polynomials, show f.totalDegree - 3 + 2 = f.totalDegree - 1 by omega]
  have hn : 2 ≤ finrank ℚ (LinearMap.ker T) := by
    have hdim := T.finrank_range_add_finrank_ker
    have hr := (LinearMap.range T).finrank_le
    exact Nat.le_of_add_le_add_left (((Nat.add_le_add_right hr 2).trans
      (h.trans_eq he.symm)).trans_eq hdim.symm)
  obtain ⟨v,hv⟩ := exists_linearIndependent_of_le_finrank hn
  let w (i : Fin 2) : Binary := (v i).val.val
  have hw (i : Fin 2) : (w i).totalDegree ≤ f.totalDegree - 3 :=
    (mem_restrictTotalDegree _ _ _).mp (v i).val.property
  refine ⟨w 0, w 1, (hw 0).trans_lt (by omega), (hw 1).trans_lt (by omega),
    ?_, ?_, (v 0).property, (v 1).property, hw 0, hw 1⟩
  · exact fun h0 => hv.ne_zero 0 (Subtype.ext (Subtype.ext h0))
  · intro c hc
    rw [C_mul'] at hc
    have heq : (1 : ℚ) • v 1 = c • v 0 := by
      rw [one_smul]
      exact Subtype.ext (Subtype.ext hc)
    exact one_ne_zero (hv.eq_of_smul_apply_eq_smul_apply 1 c 1 0 one_ne_zero heq)

end
end MO21003

#print axioms MO21003.adjoint_count
