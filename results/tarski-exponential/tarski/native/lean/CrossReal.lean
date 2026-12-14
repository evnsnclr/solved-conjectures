import CrossRaw
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Real witnesses for the version-independent package. -/
namespace TarskiCross

theorem real_raw : Raw (R := ℝ) (· + ·) (· * ·) 0 1 Neg.neg (· ≤ ·) Real.exp Inv.inv where
  add_assoc := add_assoc
  zero_add := zero_add
  neg_add := neg_add_cancel
  mul_assoc := mul_assoc
  mul_comm := mul_comm
  one_mul := one_mul
  mul_inv _ := mul_inv_cancel₀
  inv_zero := inv_zero
  distrib := mul_add
  distinct := zero_ne_one
  refl := le_refl
  trans _ _ _ := le_trans
  antisymm _ _ := le_antisymm
  total := le_total
  add_le _ _ c h := add_le_add_right h c
  nonneg_one := zero_le_one
  mul_nonneg _ _ := mul_nonneg
  complete s hn hb := by
    have hs : IsLUB s (sSup s) := isLUB_csSup hn hb
    refine ⟨sSup s, fun _ h => hs.1 h, ?_⟩
    intro ε he
    by_contra! h
    exact (sub_lt_self (sSup s) (lt_of_not_ge he)).not_ge
      (hs.2 fun z hz => le_sub_iff_add_le.mpr (h z hz))
  exp_zero := Real.exp_zero
  exp_add := Real.exp_add
  exp_pos a := (Real.exp_pos a).not_ge
  exp_inc _ _ h := (Real.exp_lt_exp.mpr (lt_of_not_ge h)).not_ge
  exp_onto a h := ⟨Real.log a, Real.exp_log (lt_of_not_ge h)⟩
  exp_tangent a := (add_comm _ a).trans_le (Real.add_one_le_exp a)

end TarskiCross
#print axioms TarskiCross.real_raw
