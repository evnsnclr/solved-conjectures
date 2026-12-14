import RadialCut

/-! Test in the lower field whether a closed projection interval
meets the curve at arbitrarily large radii. -/
noncomputable section
namespace TarskiDC.Reg.Signed
open FirstOrder FirstOrder.Language OMA.TarskiH3 MvPolynomial TarskiLift
variable {M K : Type} [L.Structure M] [Field M] [LinearOrder M] [IsOrderedRing M] {n : ℕ}

def passes (P : Fin n → Poly M n) (k : Fin n) (g : Poly M n) (a b : M) : Prop :=
  ∀ u : M, ∃ x : Fin n → M, x ∈ curve (RingHom.id M) E P k ∧
    ev (RingHom.id M) E g x ∈ Set.Icc a b ∧ u ≤ size x

theorem passes_def (ha : Agrees M) (P : Fin n → Poly M n) (k : Fin n)
    (g : Poly M n) (b : M) : (Set.univ : Set M).Definable₁ L {a | passes P k g a b} := by
  let p (v w : Fin 1 → M) := ∃ x : Fin n → M, x ∈ curve (RingHom.id M) E P k ∧
    (v 0 ≤ ev (RingHom.id M) E g x ∧ ev (RingHom.id M) E g x ≤ b) ∧ w 0 ≤ size x
  have hd : Defs.D fun v => ∀ w, p v w := by
    apply Defs.allVec p
    apply Defs.someVec (fun (v : Fin 1 ⊕ Fin 1 → M) (x : Fin n → M) =>
      x ∈ curve (RingHom.id M) E P k ∧
        (v (.inl 0) ≤ ev (RingHom.id M) E g x ∧ ev (RingHom.id M) E g x ≤ b) ∧
          v (.inr 0) ≤ size x)
    let i := (Sum.inr : Fin n → ((Fin 1 ⊕ Fin 1) ⊕ Fin n))
    apply Defs.conj ((curve_def (RingHom.id M) P k ha).preimage_comp i)
    have hg := ev_term (RingHom.id M) ha g i
    have hsize := ev_term (RingHom.id M) ha (sizePoly : Poly M n) i
    simp only [ev_size] at hsize
    exact Defs.conj
      (Defs.conj (Defs.le ha (Defs.var (Sum.inl (.inl 0) : (Fin 1 ⊕ Fin 1) ⊕ Fin n)) hg) (Defs.le ha hg (Defs.const b)))
      (Defs.le ha (Defs.var (Sum.inl (.inr 0) : (Fin 1 ⊕ Fin 1) ⊕ Fin n)) hsize)
  unfold Set.Definable₁
  unfold Defs.D at hd
  convert hd using 1
  ext v
  exact ⟨fun h w => h (w 0), fun h u => h (fun _ => u)⟩

variable [L.Structure K] [Field K] [LinearOrder K] [IsOrderedRing K] {f : M →+* K}

theorem Pair.eval_vector (h : Pair f) (p : Poly M n) (x : Fin n → M) :
    ev f E p (f ∘ x) = f (ev (RingHom.id M) E p x) := by
  unfold ev
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [eval₂_add, hp, hq, map_add]
  | mul_X p i hp =>
    rw [eval₂_mul, eval₂_mul, hp, map_mul]
    cases i <;> simp [graph, h.exp]

theorem Pair.curve_vector (h : Pair f) (P : Fin n → Poly M n) (k : Fin n) (x : Fin n → M) :
    f ∘ x ∈ curve f E P k ↔ x ∈ curve (RingHom.id M) E P k := by
  simp only [curve, Set.mem_ofPred_eq, h.eval_vector, map_eq_zero_iff f h.mono.injective]

end TarskiDC.Reg.Signed
#print axioms TarskiDC.Reg.Signed.passes_def
#print axioms TarskiDC.Reg.Signed.Pair.curve_vector
