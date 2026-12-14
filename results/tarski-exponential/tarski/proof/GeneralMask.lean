import GeneralJac

/-!
Preserve the original set of exponential slots under row replacement.
The mask operator substitutes zero for each inactive exponential variable.
It commutes with graph differentiation, including the inactive-variable
term, because the corresponding partial derivative is multiplied by its
own variable.
-/
noncomputable section
namespace TarskiDC.Reg
open TarskiLift MvPolynomial
variable {M N : Type} [Field M] [Field N] {n : ℕ} (s : Fin n → Bool)

def prune : Poly M n →+* Poly M n :=
  eval₂Hom C (Sum.elim (fun i => X (.inl i)) (fun i => if s i then X (.inr i) else 0))

def Clean (p : Poly M n) : Prop := prune s p = p

@[simp] theorem prune_X (i : Fin n) :
    prune (M := M) s (X (.inl i)) = X (.inl i) := by simp [prune]

@[simp] theorem prune_Y (i : Fin n) :
    prune (M := M) s (X (.inr i)) = if s i then X (.inr i) else 0 := by simp [prune]

@[simp] theorem prune_C (a : M) : prune s (C a) = C a := by simp [prune]

@[simp] theorem prune_prune (p : Poly M n) : prune s (prune s p) = prune s p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    cases i with
    | inl i => simp [hp]
    | inr i => cases h : s i <;> simp [h, hp]

theorem clean_all (p : Poly M n) : Clean (fun _ => true) p := by
  unfold Clean
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => cases i <;> simp [hp]

theorem gradPoly_mul (p q : Poly M n) (j : Fin n) :
    gradPoly (p*q) j = gradPoly p j * q + p * gradPoly q j := by
  simp only [gradPoly, pderiv_mul]
  ring

theorem gradPoly_add (p q : Poly M n) (j : Fin n) :
    gradPoly (p+q) j = gradPoly p j + gradPoly q j := by
  simp only [gradPoly, map_add]
  ring

theorem prune_grad (p : Poly M n) (j : Fin n) :
    prune s (gradPoly p j) = gradPoly (prune s p) j := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [gradPoly]
  | add p q hp hq => simp only [map_add, gradPoly_add, hp, hq]
  | mul_X p i hp =>
    rw [gradPoly_mul, map_add, map_mul, map_mul, hp, map_mul, gradPoly_mul]
    cases i with
    | inl i =>
      by_cases h : i = j <;> simp [gradPoly, h]
    | inr i =>
      by_cases h : i = j
      · subst i
        cases h : s j <;> simp [gradPoly, h]
      · cases he : s i <;> simp [gradPoly, h, he]

theorem clean_det {P : Fin n → Poly M n} (h : ∀ i, Clean s (P i)) :
    Clean s (detPoly P) := by
  unfold Clean detPoly
  rw [RingHom.map_det]
  congr 1
  apply Matrix.ext
  intro i j
  change prune s (gradPoly (P i) j) = gradPoly (P i) j
  rw [prune_grad, show prune s (P i) = P i from h i]

theorem clean_update {P : Fin n → Poly M n} {p : Poly M n}
    (h : ∀ i, Clean s (P i)) (k : Fin n) (hp : Clean s p) :
    ∀ i, Clean s (Function.update P k p i) := by
  intro i
  by_cases h' : i = k
  · simpa [h'] using hp
  · rw [Function.update_of_ne h']
    exact h i

theorem clean_D {P : Fin n → Poly M n} {p : Poly M n} (h : ∀ i, Clean s (P i))
    (k : Fin n) (hp : Clean s p) : Clean s (D P k p) :=
  clean_det s (clean_update s h k hp)

/-- Generate the ideal *after* applying the mask, so that every
replacement equation tested for regularity uses only permitted slots. -/
theorem masked_ideal (f : M →+* N) (d : N → N) (P : Fin n → Poly M n)
    (k : Fin n) (a : Fin n → N) (hP : ∀ i, Clean s (P i))
    (htan : ∀ p, Clean s p → ev f d p a = 0 → ev f d (D P k p) a = 0) :
    ∃ (m : ℕ) (q : Fin m → Poly M n) (c : Fin m → Fin m → Poly M n),
      (∀ i, ev f d (q i) a = 0) ∧
      (∀ i x, ev f d (D P k (q i)) x = ∑ j, ev f d (c i j) x * ev f d (q j) x) ∧
      ∀ x, (∀ i, ev f d (q i) x = 0) → ∀ p, Clean s p → ev f d p a = 0 → ev f d p x = 0 := by
  let I : Ideal (Poly M n) := RingHom.ker ((eval₂Hom f (graph d id a)).comp (prune s))
  have hI (p : Poly M n) : p ∈ I ↔ ev f d (prune s p) a = 0 := Iff.rfl
  obtain ⟨m, q, hq⟩ := Submodule.fg_iff_exists_fin_generating_family.mp I.fg_of_isNoetherianRing
  let Q := fun i => prune s (q i)
  have qzero (i) : ev f d (Q i) a = 0 := by
    rw [show Q i = prune s (q i) from rfl, ← hI, ← hq]
    exact Submodule.subset_span (Set.mem_range_self i)
  have qclean (i) : Clean s (Q i) := prune_prune s (q i)
  have repr (p : Poly M n) (hc : Clean s p) (hp : ev f d p a = 0) :
      ∃ c : Fin m → Poly M n, ∀ x, ev f d p x = ∑ j, ev f d (c j) x * ev f d (Q j) x := by
    have hp' : p ∈ I := (hI p).mpr (by rw [show prune s p = p from hc]; exact hp)
    rw [← hq] at hp'
    obtain ⟨c, he⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hp'
    refine ⟨fun i => prune s (c i), fun x => ?_⟩
    conv_lhs => rw [← show prune s p = p from hc, ← he]
    simp only [ev, Q, smul_eq_mul, map_sum, map_mul, eval₂_sum, eval₂_mul]
  choose c hc using fun i => repr (D P k (Q i)) (clean_D s hP k (qclean i))
    (htan _ (qclean i) (qzero i))
  refine ⟨m, Q, c, qzero, hc, ?_⟩
  intro x hx p hpc hp
  obtain ⟨r, hr⟩ := repr p hpc hp
  rw [hr]
  simp [hx]

end TarskiDC.Reg
#print axioms TarskiDC.Reg.masked_ideal
