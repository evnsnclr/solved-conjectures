import RawStatement
import Frozen
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Localization.Module

/-! Characterize the real Schanuel predicate by integer rows and
syntactic polynomial identities, using the same proof for either layout
of the Mathlib field and additive structures. -/
noncomputable section
namespace TarskiRaw
open TarskiExponentialFunctionProblem
variable {n : ℕ}

theorem ofNat_real (m : ℕ) : ofNat (0 : ℝ) 1 (· + ·) m = (m : ℝ) := by
  induction m with
  | zero => exact Nat.cast_zero.symm
  | succ m ih =>
    change ofNat (0 : ℝ) 1 (· + ·) m + 1 = _
    rw [ih,Nat.cast_succ]

theorem ofInt_real (m : ℤ) : ofInt (0 : ℝ) 1 (· + ·) Neg.neg m = (m : ℝ) := by
  cases m with
  | ofNat k => exact (ofNat_real k).trans (Int.cast_natCast _).symm
  | negSucc k =>
    change -ofNat (0 : ℝ) 1 (· + ·) (Nat.succ k) = _
    simp [ofNat_real]

theorem sum_real (x : Fin n → ℝ) : sum 0 (· + ·) x = ∑ i, x i := by
  induction n with
  | zero =>
    change (0 : ℝ) = _
    simp
  | succ k ih =>
    change x 0 + sum 0 (· + ·) (fun i : Fin k => x i.succ) = _
    rw [ih,Fin.sum_univ_succ]

theorem rows_iff (x : Fin n → ℝ) :
    (∀ m : Fin n → Int,
      sum 0 (· + ·) (fun i => ofInt 0 1 (· + ·) Neg.neg (m i) * x i) = 0 →
      ∀ i, m i = Int.ofNat 0) ↔ LinearIndependent ℚ x := by
  rw [← LinearIndependent.iff_fractionRing ℤ ℚ, Fintype.linearIndependent_iff]
  simp only [sum_real,ofInt_real,zsmul_eq_mul]
  rfl

def polynomial (p : Expr n) : MvPolynomial (Fin n) ℤ :=
  eval 0 1 (· + ·) (· * ·) Neg.neg p MvPolynomial.X

theorem eval_poly (p : Expr n) (v : Fin n → ℝ) :
    MvPolynomial.aeval v (polynomial p) = eval 0 1 (· + ·) (· * ·) Neg.neg p v := by
  induction p with
  | zero => exact map_zero _
  | one => exact map_one _
  | var i => exact MvPolynomial.aeval_X v i
  | add p q hp hq =>
    change MvPolynomial.aeval v (polynomial p + polynomial q) = _
    rw [map_add,hp,hq]; rfl
  | mul p q hp hq =>
    change MvPolynomial.aeval v (polynomial p * polynomial q) = _
    rw [map_mul,hp,hq]; rfl
  | neg p hp =>
    change MvPolynomial.aeval v (-polynomial p) = _
    rw [map_neg,hp]; rfl

theorem syntax_nat (k : ℕ) :
    ∃ e : Expr n, polynomial e = MvPolynomial.C (k : ℤ) := by
  induction k with
  | zero => exact ⟨.zero, by rw [Nat.cast_zero,map_zero]; rfl⟩
  | succ k ih =>
    obtain ⟨e,he⟩ := ih
    refine ⟨.add e .one,?_⟩
    change polynomial e + 1 = _
    rw [he,Nat.cast_succ,map_add,map_one]

theorem syntax_int (k : ℤ) :
    ∃ e : Expr n, polynomial e = MvPolynomial.C k := by
  cases k with
  | ofNat m => exact syntax_nat m
  | negSucc m =>
    obtain ⟨e,he⟩ := syntax_nat (n := n) (m+1)
    refine ⟨.neg e,?_⟩
    change -polynomial e = _
    rw [he,← map_neg]; rfl

theorem syntax_surjective : Function.Surjective (polynomial (n := n)) := by
  intro p
  induction p using MvPolynomial.induction_on with
  | C k => exact syntax_int k
  | add p q hp hq =>
    obtain ⟨a,rfl⟩ := hp
    obtain ⟨b,rfl⟩ := hq
    exact ⟨.add a b,rfl⟩
  | mul_X p i hp =>
    obtain ⟨a,rfl⟩ := hp
    exact ⟨.mul a (.var i),rfl⟩

theorem syntax_iff (v : Fin n → ℝ) :
    (∀ p : Expr n, eval 0 1 (· + ·) (· * ·) Neg.neg p v = 0 →
        ∀ w : Fin n → ℝ, eval 0 1 (· + ·) (· * ·) Neg.neg p w = 0) ↔
      AlgebraicIndependent ℚ v := by
  have : Algebra.IsAlgebraic ℤ ℚ := IsLocalization.isAlgebraic ℚ (nonZeroDivisors ℤ)
  rw [← Algebra.IsAlgebraic.algebraicIndependent_iff ℤ ℚ, algebraicIndependent_iff]
  simp_rw [← eval_poly]
  constructor
  · intro h p hp
    obtain ⟨e,rfl⟩ := syntax_surjective p
    apply MvPolynomial.map_injective (σ := Fin n) (algebraMap ℤ ℝ)
      (FaithfulSMul.algebraMap_injective ℤ ℝ)
    apply MvPolynomial.funext
    intro w
    rw [map_zero,map_zero,MvPolynomial.eval_map]
    exact h e hp w
  · intro h p hp w
    rw [h _ hp,map_zero]

theorem generators_iff {F E : Type} [Field F] [Field E] [Algebra F E] (S : Set E) :
    (∃ v : Fin n → E, (∀ i, v i ∈ S) ∧ AlgebraicIndependent F v) ↔
      n ≤ Algebra.trdeg F (IntermediateField.adjoin F S) := by
  let K := IntermediateField.adjoin F S
  let U : Set K := {y | (y : E) ∈ S}
  have hu : Subtype.val '' U = S := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact hx
    · intro hy
      exact ⟨⟨y,IntermediateField.subset_adjoin F S hy⟩,hy,rfl⟩
  have ht : IntermediateField.adjoin F U = ⊤ := by
    apply K.lift_injective
    rw [IntermediateField.lift_adjoin,IntermediateField.lift_top,hu]
  have halg : Algebra.IsAlgebraic (Algebra.adjoin F U) K := by
    rw [← IntermediateField.isAlgebraic_adjoin_iff_top,ht]
    infer_instance
  constructor
  · rintro ⟨v,hv,hi⟩
    let w : Fin n → K := fun i => ⟨v i,IntermediateField.subset_adjoin F S (hv i)⟩
    have hw : AlgebraicIndependent F w := AlgebraicIndependent.of_comp K.val hi
    simpa using hw.cardinalMk_le_trdeg
  · intro h
    obtain ⟨T,hT,hb⟩ := exists_isTranscendenceBasis_subset (R := F) U
    have hle : Cardinal.mk (Fin n) ≤ Cardinal.mk T := by
      rw [hb.cardinalMk_eq_trdeg]
      simpa using h
    obtain ⟨f⟩ := (Cardinal.le_def _ _).mp hle
    exact ⟨fun i => (f i).val.val, fun i => hT (f i).property,
      (hb.1.comp f f.injective).map' (f := K.val) Subtype.val_injective⟩

theorem iff_statement : RealSchanuelConjecture ↔
    Statement ℝ 0 1 (· + ·) (· * ·) Neg.neg Real.exp := by
  unfold Statement RealSchanuelConjecture
  simp_rw [rows_iff,syntax_iff]
  refine forall_congr' fun n => forall_congr' fun x => imp_congr_right fun _ =>
    (generators_iff (F := ℚ) (n := n) (Set.range x ∪ Set.range (Real.exp ∘ x))).symm.trans ?_
  refine exists_congr fun v => and_congr_left fun _ => forall_congr' fun i => ?_
  simp only [Set.mem_union,Set.mem_range,Function.comp_apply]
  exact ⟨fun h => h.elim (fun ⟨j,hj⟩ => ⟨j,Or.inl hj.symm⟩)
      (fun ⟨j,hj⟩ => ⟨j,Or.inr hj.symm⟩),
    fun ⟨j,hj⟩ => hj.elim (fun h => Or.inl ⟨j,h.symm⟩) (fun h => Or.inr ⟨j,h.symm⟩)⟩

end TarskiRaw
#print axioms TarskiRaw.iff_statement
