import AxAdjoin

/-! A maximal field of feasible approximation has all ambient values.
A missing value either has infinite order modulo the base or has least
positive order n. In the second case we adjoin an nth root of an element
of the base of the prescribed power value. -/

namespace TarskiAx
open IntermediateField
variable {C K Γ : Type} [Field C] [Field K] [Algebra C K] [CharZero C] [CharZero K]
  [LinearOrderedCommGroupWithZero Γ] {v : Valuation K Γ}
  {χ : Weight v} {A : IntermediateField C K} {x : K}

omit [CharZero K] in
lemma good_root (H : Scale C v) {d : Derivation C K K}
    {n : ℕ} (hn : 0 < n) (h : Good χ d (x^n)) : Good χ d x := by
  cases n with
  | zero => exact False.elim (lt_irrefl _ hn)
  | succ n =>
    intro hx
    have he := h (pow_ne_zero (n+1) hx)
    have heq : d (x^(n+1)) - χ.w (x^(n+1)) * x^(n+1) =
        (↑(n+1) : K) * x^n * (d x - χ.w x * x) := by
      rw [χ.pow hx, d.leibniz_pow, Nat.add_sub_cancel, smul_eq_mul,
        nsmul_eq_mul, pow_succ]
      ring
    rw [heq, map_mul, map_mul, H.nat _ hn.ne', one_mul, pow_succ, map_mul] at he
    exact lt_of_mul_lt_mul_left he zero_le

def Full (v : Valuation K Γ) (A : IntermediateField C K) : Prop :=
  ∀ x : K, ∃ a : A, v x = v (a : K)

theorem SaturatedEuler.full [IsAlgClosed K] (H : Scale C v) (h : SaturatedEuler χ A) :
    Full v A := by
  classical
  intro x
  by_cases hx : x = 0
  · exact ⟨0, by simp [hx]⟩
  let P (n : ℕ) := 0 < n ∧ ∃ a : A, v x ^ n = v (a : K)
  by_cases he : ∃ n, P n
  · let n := Nat.find he
    obtain ⟨hn,a,ha⟩ : P n := Nat.find_spec he
    obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (a : K) hn
    have hv : v z = v x := by
      apply (pow_left_inj₀ zero_le zero_le hn.ne').mp
      rw [← map_pow, hz, ha]
    have hz' := vne v (hv.trans_ne (vpos v hx).ne')
    have hza : z^n ∈ A := hz.symm ▸ a.property
    have hg : Gets C χ (A : Set K) z := by
      exact Request.imp (Gets.mem (χ := χ) (C := C) hza) fun _ => good_root H hn
    have hi : z ∈ A := by
      apply h.torsion hn hz' hza hg
      intro m hm hmn b heq
      exact Nat.find_min he hmn ⟨hm, b, by rw [← hv]; exact heq⟩
    exact ⟨⟨z,hi⟩,hv.symm⟩
  have hi : x ∈ A := h.new_value hx (fun n hn a ha => he ⟨n,hn,a,ha⟩)
  exact ⟨⟨x,hi⟩,rfl⟩

/- A better approximation exists unless the target itself is in the field. -/
omit [CharZero C] [CharZero K] in
theorem Full.improve (H : Scale C v) (h : Full v A) (hx : x ∉ A) (a : A) :
    ∃ b : A, v (x - b) < v (x - a) := by
  have hx' : x - a ≠ 0 := sub_ne_zero.mpr (fun e => hx (e.symm ▸ a.property))
  obtain ⟨z,hz⟩ := h (x-a)
  have hp := vpos v hx'
  have hv : v ((x-a)/z) = 1 := by rw [v.map_div, ← hz, div_self hp.ne']
  obtain ⟨c,hc⟩ := H.residue _ hv.le
  let b := a + z * algebraMap C A c
  have hz' := vne v (hz.symm.trans_ne hp.ne')
  refine ⟨b, ?_⟩
  have hq : x - (b : K) = ((x-a)/z - algebraMap C K c) * z := by
    simp only [b, IntermediateField.coe_add, IntermediateField.coe_mul,
      show (↑(algebraMap C A c) : K) = algebraMap C K c from rfl, sub_mul, div_mul_cancel₀ _ hz']
    ring
  rw [hq,map_mul,hz]
  exact mul_lt_of_lt_one_left (vpos v hz') hc

end TarskiAx
