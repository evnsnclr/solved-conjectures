import RankSplit

/-!
Induct on transcendence degree in an algebraically closed valued field.
At the top scale charge the inputs whose residue is zero and the values
seen there. The other input and value ranks pass to the coefficient field.
-/
noncomputable section
namespace TarskiDC.Level
open Cardinal
variable {K C M A T : Type} [Field K] [Field M] [Algebra M K]
    {V W : ValuationSubring K} [AddCommGroup A] [AddCommGroup T]

theorem rank_trivial (h : V = ⊤) (u : Inputs V.valuation A) (t : Values V.valuation T) :
    Module.rank ℤ A + Module.rank ℤ T = 0 := by
  have hu (x : K) (hx : x ≠ 0) : V.valuation x = 1 := by
    have le (y) : V.valuation y ≤ 1 := (V.valuation_le_one_iff y).mpr (h.symm ▸
      ValuationSubring.mem_top y)
    exact le_antisymm (le _) ((V.valuation.one_le_val_iff hx).mpr (le _))
  have hzero (a) : u.x a = 0 := by
    by_contra hne
    exact (u.small a).ne (hu _ hne)
  have ht (b : T) : b = 0 := t.sep b (hu _ (char_ne_zero _ _))
  have : Subsingleton A := ⟨fun a b => u.inj ((hzero a).trans (hzero b).symm)⟩
  have : Subsingleton T := ⟨fun a b => (ht a).trans (ht b).symm⟩
  simp

theorem Base.lower_field (h : Base M V.valuation) (C : IntermediateField M K) :
    Base M (lower V C).valuation := by
  intro a ha
  apply (lower_equiv (V := V) (C := C)).eq_one_iff_eq_one.mp
  exact h a ha

theorem smaller_base (C : IntermediateField M K) (h : Base C W.valuation)
    (hw : W ≠ ⊤) (hf : Algebra.trdeg M K < ℵ₀) : Algebra.trdeg M C < Algebra.trdeg M K := by
  obtain ⟨z,hz⟩ := nontrivial_scale hw
  let : W.valuation.IsTrivialOn C := ⟨h⟩
  have ht := Valuation.transcendental_of_ne_one (v := W.valuation) C z
    (by rintro rfl; simp at hz) hz.ne'
  have ht' : 0 < Algebra.trdeg C K := by
    apply pos_of_ne_zero
    intro he
    exact ht ((trdeg_eq_zero_iff.mp he).isAlgebraic z)
  rw [← trdeg_add_eq (A := K) M C] at hf ⊢
  simpa only [add_zero] using
    (add_lt_add_iff_of_left_lt_aleph0 (add_lt_aleph0_iff.mp hf).1).mpr ht'

theorem rank_tower (hb : RankOneBound) (M : Type) [Field M] [CharZero M]
    (d : Cardinal.{0}) (hf : d < ℵ₀) :
    ∀ {K : Type} [Field K] [CharZero K] [IsAlgClosed K] [Algebra M K],
    Algebra.trdeg M K = d → ∀ (V : ValuationSubring K), Base M V.valuation →
    ∀ {A T : Type} [AddCommGroup A] [AddCommGroup T]
      [Module.Finite ℤ A] [Module.Finite ℤ T],
    Inputs V.valuation A → Values V.valuation T →
    Module.rank ℤ A + Module.rank ℤ T ≤ Algebra.trdeg M K := by
  induction d using WellFoundedLT.induction with
  | ind d ih =>
    intro K _ _ _ _ he V h A T _ _ _ _ u t
    by_cases htop : V = ⊤
    · rw [rank_trivial htop u t]
      exact zero_le
    have hk := he.trans_lt hf
    obtain ⟨W,C,hw,hne,hc,hres,harch⟩ := top_coefficient htop h hk
    have hlt := smaller_base C hres.1 hne hk
    have high := rank_top hb W.valuation_surjective hres harch (u.high hw hres) t.t
    have low := ih _ (hlt.trans_eq he) (hlt.trans hk) (K := C) rfl (lower V C)
      (h.lower_field C) (u.low hw hres) (t.low hw hres)
    rw [← trdeg_add_eq (A := K) M C, ← (u.residue hw hres).rank_range_add_rank_ker,
      ← (valueMap W.valuation t.t).rank_range_add_rank_ker]
    refine le_trans ?_ (add_le_add low high)
    exact le_of_eq (by ac_rfl)

end TarskiDC.Level
#print axioms TarskiDC.Level.rank_tower
