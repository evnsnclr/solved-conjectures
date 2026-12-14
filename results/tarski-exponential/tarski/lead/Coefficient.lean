import RankData

/-!
A missing residue representative over an algebraically closed, trivially
valued intermediate field produces a strictly larger trivially valued field.
This uses splitting of univariate polynomials, without a completion theorem.
-/
noncomputable section
namespace TarskiDC.Level
open Cardinal Polynomial IntermediateField
variable {K C Γ : Type} [Field K] [Field C] [Algebra C K]
    [LinearOrderedCommGroupWithZero Γ] {v : Valuation K Γ}

theorem Base.algebraic (h : Base C v) : Base (algebraicClosure C K) v := by
  letI : v.IsTrivialOn C := ⟨h⟩
  intro b hb
  change v (b : K) = 1
  by_contra hn
  have ht := Valuation.transcendental_of_ne_one (v := v) C (b : K)
    (show (b : K) ≠ 0 from fun e => hb (Subtype.ext e)) hn
  exact ht (mem_algebraicClosure_iff.mp b.property)

theorem norm_eval [IsAlgClosed C] (h : Base C v) {z : K}
    (hz : ∀ c : C, v (z - algebraMap C K c) = 1)
    (p : C[X]) (hp : p ≠ 0) : v (aeval z p) = 1 := by
  have hl (s : Multiset C) :
      v (aeval z (s.map (fun c => X - Polynomial.C c)).prod) = 1 := by
    induction s using Multiset.induction_on with
    | empty => simp
    | @cons c s ih =>
      rw [Multiset.map_cons,Multiset.prod_cons,map_mul,map_mul,ih,mul_one,
        map_sub,aeval_X,aeval_C,hz]
  conv_lhs => rw [(IsAlgClosed.splits p).eq_prod_roots]
  rw [map_mul,map_mul,aeval_C,h p.leadingCoeff (leadingCoeff_ne_zero.mpr hp),one_mul]
  exact hl _

theorem extend_base [IsAlgClosed C] (h : Base C v) {z : K}
    (hz : ∀ c : C, v (z - algebraMap C K c) = 1) :
    Base C⟮z⟯ v ∧ Transcendental C z := by
  constructor
  · intro a ha
    have hne : (a : K) ≠ 0 := fun he => ha (Subtype.ext he)
    obtain ⟨p,q,hpq⟩ := (mem_adjoin_simple_iff C (a : K)).mp a.property
    have hp : p ≠ 0 := by rintro rfl; simp at hpq; contradiction
    have hq : q ≠ 0 := by rintro rfl; simp at hpq; contradiction
    change v (a : K) = 1
    rw [hpq,map_div₀,norm_eval h hz p hp,norm_eval h hz q hq,div_one]
  · rintro ⟨p,hp,he⟩
    have hv := norm_eval h hz p hp
    rw [he,map_zero] at hv
    exact zero_ne_one hv

theorem trdeg_drop {z : K} (hf : Algebra.trdeg C K < ℵ₀) (hz : Transcendental C z) :
    Algebra.trdeg C⟮z⟯ K < Algebra.trdeg C K := by
  have ha : 0 < Algebra.trdeg C C⟮z⟯ := by
    apply pos_of_ne_zero
    intro h
    have hi := trdeg_eq_zero_iff.mp h
    have hz' := hi.isAlgebraic (⟨z,mem_adjoin_simple_self C z⟩ : C⟮z⟯)
    exact hz (hz'.algHom C⟮z⟯.val)
  rw [← trdeg_add_eq C C⟮z⟯] at hf ⊢
  simpa only [zero_add] using
    (add_lt_add_iff_of_right_lt_aleph0 (add_lt_aleph0_iff.mp hf).2).mpr ha

theorem trdeg_sub (C : Type) [Field C] [Algebra C K] (D : IntermediateField C K) :
    Algebra.trdeg D K ≤ Algebra.trdeg C K := by
  rw [← trdeg_add_eq C D]
  exact le_add_self

end TarskiDC.Level
#print axioms TarskiDC.Level.extend_base
#print axioms TarskiDC.Level.trdeg_drop
