import GapBase
import Mathlib.Algebra.BigOperators.Fin

/-!
Two choices of three coordinates, related by an integral unimodular matrix.
The place at infinity uses (n,a,b), all finite places use (n,n+a,n+b).
-/
namespace Gap364.Generic

noncomputable section

def vals (n a b : ℕ) : Fin 5 → ℚ :=
  ![(n : ℚ), (a : ℚ), (b : ℚ), ((n+a : ℕ) : ℚ), ((n+b : ℕ) : ℚ)]

def frame : Bool → Fin 3 → Fin 5
  | false => ![0,1,2]
  | true  => ![0,3,4]

def shear : (Matrix (Fin 3) (Fin 3) ℤ)ˣ :=
  ⟨!![1,0,0; -1,1,0; -1,0,1], !![1,0,0; 1,1,0; 1,0,1],
    by simp [Matrix.one_fin_three],
    by simp [Matrix.one_fin_three]⟩

def changeMat : Bool → (Matrix (Fin 3) (Fin 3) ℤ)ˣ
  | false => 1
  | true => shear

theorem base_eq (n a b : ℕ) :
    vals n a b ∘ frame false = ![(n : ℚ), (a : ℚ), (b : ℚ)] := by
  funext i
  fin_cases i <;> rfl

theorem relation (n a b : ℕ) (j : Bool) :
    ((changeMat j).val.map (Int.castRingHom ℚ)).mulVec
        (vals n a b ∘ frame j) = vals n a b ∘ frame false := by
  cases j
  · simp [changeMat]
  · funext i
    fin_cases i <;>
      simp [changeMat, shear, frame, vals, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

theorem prod0 (n a b : ℕ) :
    (∏ i, vals n a b (frame false i)) = ((n*a*b : ℕ) : ℚ) := by
  rw [Fin.prod_univ_three]
  simp only [Nat.cast_mul]
  rfl

theorem prod1 (n a b : ℕ) :
    (∏ i, vals n a b (frame true i)) = ((n*(n+a)*(n+b) : ℕ) : ℚ) := by
  rw [Fin.prod_univ_three]
  simp only [Nat.cast_mul]
  rfl

theorem entries {n a b : ℕ} (h : Near n a b) (i : Fin 5) :
    ∃ k : ℕ, vals n a b i = (k : ℚ) ∧ 0 < k ∧ k ≤ n+b ∧
      k ∣ n*(n+a)*(n+b)*a*b := by
  have hn := h.hn
  have ha := h.ha
  have hab := h.hab
  fin_cases i
  · refine ⟨n,rfl,hn,by omega,(n+a)*(n+b)*a*b,?_⟩
    ring
  · refine ⟨a,rfl,ha,by omega,n*(n+a)*(n+b)*b,?_⟩
    ring
  · refine ⟨b,rfl,by omega,by omega,n*(n+a)*(n+b)*a,?_⟩
    ring
  · refine ⟨n+a,rfl,by omega,by omega,n*(n+b)*a*b,?_⟩
    ring
  · refine ⟨n+b,rfl,by omega,le_rfl,n*(n+a)*a*b,?_⟩
    ring

theorem numeric {n a b : ℕ} (h : Near n a b)
    {X Y R C : ℝ}
    (lower : 3*X + Real.log ((n*(n+a)*(n+b) : ℕ) : ℝ)
      - Real.log ((1 : ℕ) : ℝ) - Real.log ((n*a*b : ℕ) : ℝ) ≤ Y)
    (upper : Y ≤ (3+1/4 : ℝ) * X + R + C)
    (height : X ≤ Real.log ((n+b : ℕ) : ℝ))
    (radical : R ≤ (3/2 : ℝ) * Real.log ((n+b : ℕ) : ℝ) + 2 * Real.log b) :
    Real.log n ≤ 16 * Real.log b + (7 * Real.log 2 + 4 * C) := by
  have hn := h.hn
  have ha := h.ha
  have hb := h.hb
  have hab := h.hab
  have hbn := h.hbn
  have mono (x y : ℕ) (hx : 0 < x) (hxy : x ≤ y) :
      Real.log x ≤ Real.log y :=
    Real.log_le_log (by positivity) (by exact_mod_cast hxy)
  have log_upper : Real.log ((n+b : ℕ) : ℝ) ≤ Real.log n + Real.log 2 := by
    rw [← Real.log_mul (by positivity) (by norm_num)]
    apply Real.log_le_log (by positivity)
    exact_mod_cast (show n+b ≤ n*2 by omega)
  have hb' : 0 < b := by omega
  simp only [Nat.cast_mul, Nat.cast_one, Real.log_one] at lower
  repeat rw [Real.log_mul (by positivity) (by positivity)] at lower
  linarith only [lower, upper, height, radical, log_upper,
    mono n (n+a) hn (by omega), mono n (n+b) hn (by omega), mono a b ha hab.le]

end
end Gap364.Generic
