import OAI.NumberTheory.Vojta.Unbounded.LinearForms.UniformBound
import OAI.NumberTheory.Transcendence.Arith.Gauge.NFLaws
import Mathlib.Algebra.BigOperators.Fin

/-!
# The rational configuration

Any three distinct evaluations recover every coordinate by interpolation.
The local basis changes used in the arithmetic estimate are integral shears.
-/
namespace Buchi.Forms
noncomputable section

abbrev Mark := Fin 27
abbrev Coord := Option (Option Mark)
def mark (i : Mark) : Coord := some (some i)
def val (b c : ℤ) : Coord → ℤ
  | none => 1
  | some none => b
  | some (some i) => c + i.val * b + (i.val : ℤ)^2

def point (b c : ℤ) (r : Coord) : ℚ := val b c r

def frame (i : Mark) : Fin 3 → Coord := ![none, some none, mark i]

def change (i : Mark) : (Matrix (Fin 3) (Fin 3) ℤ)ˣ :=
  let t : ℤ := i.val
  ⟨!![1,0,0; 0,1,0; -(t^2),-t,1], !![1,0,0; 0,1,0; t^2,t,1],
   by simp [Matrix.one_fin_three], by simp [Matrix.one_fin_three]⟩

theorem base (b c : ℤ) :
    point b c ∘ frame 0 = ![1, (b : ℚ), (c : ℚ)] := by
  funext i
  fin_cases i <;> simp [frame, point, val, mark]

theorem relation (b c : ℤ) (i : Mark) :
    ((change i).val.map (Int.castRingHom ℚ)).mulVec (point b c ∘ frame i) =
      point b c ∘ frame 0 := by
  rw [base]
  funext k
  fin_cases k <;>
    simp [change, frame, point, val, mark, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  ring

private def weights : Coord → ℚ × ℚ × ℚ
  | none => (1,0,0)
  | some none => (0,1,0)
  | some (some i) => ((i.val : ℚ)^2, i.val, 1)

private theorem expand (r : Coord) (b c : ℤ) :
    point b c r = (weights r).1 + (weights r).2.1 * b + (weights r).2.2 * c := by
  rcases r with _ | (_ | i) <;> simp [point,val,weights]
  ring

private def coeff (r : Coord) (i j k : Mark) : ℚ :=
  let x : ℚ := i.val
  let y : ℚ := j.val
  let z : ℚ := k.val
  ((weights r).1 - (y+z)*(weights r).2.1 + y*z*(weights r).2.2) / ((x-y)*(x-z))

private theorem interp (x y z A B C b c : ℚ) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    A + B*b + C*c =
      (A-(y+z)*B+y*z*C)/((x-y)*(x-z)) * (c+x*b+x^2) +
      (A-(z+x)*B+z*x*C)/((y-z)*(y-x)) * (c+y*b+y^2) +
      (A-(x+y)*B+x*y*C)/((z-x)*(z-y)) * (c+z*b+z^2) := by
  have h₁ := sub_ne_zero.mpr hxy
  have h₂ := sub_ne_zero.mpr hxz
  have h₃ := sub_ne_zero.mpr hyz
  have h₄ := sub_ne_zero.mpr hxy.symm
  have h₅ := sub_ne_zero.mpr hxz.symm
  have h₆ := sub_ne_zero.mpr hyz.symm
  field_simp
  ring

def triple (i j k : Mark) : Fin 3 → Mark := ![i,j,k]
def factors (r : Coord) (i j k : Mark) : Fin 3 → ℚ :=
  ![coeff r i j k, coeff r j k i, coeff r k i j]

theorem recover (r : Coord) (b c : ℤ) {i j k : Mark}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    point b c r = ∑ l, factors r i j k l * point b c (mark (triple i j k l)) := by
  have cast_ne {m n : Mark} (h : m ≠ n) : (m.val : ℚ) ≠ n.val := by
    exact_mod_cast (mt Fin.ext h : m.val ≠ n.val)
  rw [expand r, Fin.sum_univ_three]
  simp only [factors, triple, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    point, mark, val, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
  exact interp _ _ _ _ _ _ _ _ (cast_ne hij) (cast_ne hik) (cast_ne hjk)

end
end Buchi.Forms
