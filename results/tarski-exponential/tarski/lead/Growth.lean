import Residue

/-! The growth scheme in the reduction to Ressayre's theorem,
Berarducci and Gallinaro, Proposition 4.10. No square roots are needed. -/
namespace TarskiDC

variable {K : Type} [Field K] [LinearOrder K] [IsOrderedRing K]

def Growth (F : K → K) : Prop :=
  ∀ n : ℕ, ∀ x : K, 4 * (n : K)^2 < x → x^n < F x

theorem ExpLaws.growth {F : K → K} (h : ExpLaws F) : Growth F := by
  intro n x hx
  have xp : 0 < x := lt_of_le_of_lt (by positivity) hx
  by_cases hn : n = 0
  · rw [hn,pow_zero]
    exact (lt_add_of_pos_right _ xp).trans_le (h.tangent x)
  have hp : 0 < n := Nat.pos_of_ne_zero hn
  have hn' : 0 < (n:K) := Nat.cast_pos.mpr hp
  let t := x / (n * 2 : K)
  have hxt : x < t ^ 2 := by
    unfold t
    rw [div_pow, lt_div_iff₀ (by positivity)]
    convert mul_lt_mul_of_pos_left hx xp using 1 <;> ring
  have ht : 0 < t := by unfold t; positivity
  have he : t < F t := (lt_add_of_pos_left _ one_pos).trans_le (h.tangent t)
  calc
    x^n < (F t ^ 2)^n :=
      pow_lt_pow_left₀ (hxt.trans_le (pow_le_pow_left₀ ht.le he.le _)) xp.le hn
    _ = F x := by
      rw [← pow_mul,Nat.mul_comm,← h.mult,Nat.cast_mul,Nat.cast_ofNat]
      exact congrArg F (mul_div_cancel₀ _ (by positivity : (n : K) * 2 ≠ 0))

end TarskiDC
