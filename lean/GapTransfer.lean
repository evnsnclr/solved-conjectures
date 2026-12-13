import GapReference
import GapFinish

/-!
Check the application against an independent description of the target
compiled with only Mathlib. No advanced number theory is imported here.
-/
namespace Gap364

theorem matches_reference (h : LogBound) : Reference364.FormalTarget :=
  finish h

theorem squarefull_iff (x : ℕ) : Reference364.Squarefull x ↔ x.Powerful := by
  constructor
  · intro h p hp
    obtain ⟨hprime,hdvd,_⟩ := Nat.mem_primeFactors.mp hp
    rw [pow_two]
    exact h p hprime hdvd
  · intro h p hprime hdvd
    by_cases hx : x = 0
    · rw [hx]
      exact dvd_zero _
    rw [← pow_two]
    exact h p (hprime.mem_primeFactors hdvd hx)

theorem matches_positive (h : LogBound) : Reference364.PositiveTriples := by
  obtain ⟨c,hc,hall⟩ := all_shifts_of_logBound h
  refine ⟨c,hc,?_⟩
  intro x y z _hx hxy hyz hx hy hz
  have py : (x + (y-x)).Powerful := by
    rw [Nat.add_sub_of_le hxy.le]
    exact (squarefull_iff _).mp hy
  have pz : (x + (z-x)).Powerful := by
    rw [Nat.add_sub_of_le (hxy.trans hyz).le]
    exact (squarefull_iff _).mp hz
  exact hall x (y-x) (z-x) (by omega) (by omega) ((squarefull_iff x).mp hx) py pz

end Gap364

#print axioms Gap364.matches_reference
#print axioms Gap364.matches_positive
#print axioms Gap364.squarefull_iff
