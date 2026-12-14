import Threshold
import Reference

example : OMA.R_oeis_a000705_R1.H2 = Reference.h2 := rfl
example : Reference.h2 := OMA.oeisH2
example : (2 : ℝ) ^ (1 : ℝ) = ((1 : ℝ) + 1) / (1 : ℝ) := by norm_num
example (p q a b : ℕ) (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (ha : 0 < a) (hb : 0 < b) (e : ℚ) (he : 0 < e) :
    (p : ℝ) ^ (e : ℝ) = ((a : ℝ) + 1) / a →
    (q : ℝ) ^ (e : ℝ) ≠ ((b : ℝ) + 1) / b :=
  OMA.oeisH2 p q a b hp hq hne ha hb _ (by exact_mod_cast he)
#print axioms OMA.threshold_base_two
#print axioms OMA.oeisH2
