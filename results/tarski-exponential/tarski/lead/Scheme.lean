import Search

/-! A concrete definable completeness scheme. In ovolee37's level-indexed
syntax, d and d+1 are reserved for two upper bounds, and d+2 is the object
variable. Substitute zero for both reserved slots to avoid capture. -/

open FirstOrder FirstOrder.Language OMA.TarskiH3

namespace TarskiDC

def ex (k : ℕ) (a : OForm) : OForm := .imp (.all k (.imp a .bot)) .bot
def both (a b : OForm) : OForm := .imp (.imp a (.imp b .bot)) .bot

def trim (d : ℕ) (p : OForm) : OForm :=
  (p.substB d .zero).substB (d+1) .zero

def upper (d : ℕ) (a : OForm) (i : ℕ) : OForm :=
  .all (d+2) (.imp a (.le (.bvar (d+2)) (.bvar i)))

def body (d : ℕ) (p : OForm) : OForm :=
  let a := trim d p
  let u := upper d a
  .imp (ex d (ex (d+1) (ex (d+2) a)))
    (.imp (ex d (ex (d+1) (u d)))
      (ex d (.all (d+1) (both (u d) (.imp (u (d+1)) (.le (.bvar d) (.bvar (d+1))))))))

theorem term_zero (k n : ℕ) (hk : k < n) (t : OTerm) :
    (t.substB k .zero).isBounded n = t.isBounded n := by
  induction t with
  | bvar j =>
    by_cases h : j = k
    · simp [h, OTerm.substB, OTerm.isBounded, hk]
    · simp [h, OTerm.substB, OTerm.isBounded]
  | fvar _ | zero | one => rfl
  | neg t ih | exp t ih => exact ih
  | add a b ih jh | mul a b ih jh => simp [OTerm.substB, OTerm.isBounded, ih, jh]

theorem form_zero (k n : ℕ) (hk : k < n) (p : OForm) :
    (p.substB k .zero).isBounded n = p.isBounded n := by
  induction p generalizing n with
  | bot => rfl
  | eq _ _ | le _ _ => simp [OForm.substB, OForm.isBounded, term_zero k n hk]
  | imp a b ih jh => simp [OForm.substB, OForm.isBounded, ih n hk, jh n hk]
  | all i a ih =>
    simp only [OForm.substB]
    split
    · rfl
    · simp [OForm.isBounded, ih (n+1) (by omega)]

theorem body_bound (d : ℕ) (p : OForm) :
    (body d p).isBounded d = p.isBounded (d+3) := by
  have htrim : (trim d p).isBounded (d+3) = p.isBounded (d+3) :=
    (form_zero (d+1) (d+3) (by omega) _).trans (form_zero d (d+3) (by omega) _)
  simp [body, ex, both, upper, OForm.isBounded, OTerm.isBounded, htrim]
  intro h; exact ⟨⟨h, by omega⟩, h⟩

def ax (d : ℕ) (p : OForm) (hp : p.isBounded (d+3) = true) : L.Sentence :=
  (toBF (body d p) ((body_bound d p).trans hp)).alls

def scheme : L.Theory := {φ | ∃ d p hp, ax d p hp = φ}

section Semantics

variable {M : Type*} [L.Structure M]

theorem realize_ex (ρ σ : ℕ → M) (k : ℕ) (p : OForm) :
    (ex k p).Realize M ρ σ ↔ ∃ x : M, p.Realize M ρ (Function.update σ k x) := by
  classical
  simp [ex, OForm.Realize]

theorem realize_both (ρ σ : ℕ → M) (a b : OForm) :
    (both a b).Realize M ρ σ ↔ a.Realize M ρ σ ∧ b.Realize M ρ σ := by
  classical
  simp only [both, OForm.Realize]
  tauto

def leR (a b : M) : Prop := Structure.RelMap (L := L) rLe ![a,b]
def zeroR (M : Type*) [L.Structure M] : M := Structure.funMap (L := L) fZero Fin.elim0

def SupProperty (P : M → Prop) : Prop :=
  (∃ x, P x) → (∃ y, ∀ x, P x → leR x y) →
  ∃ y, ∀ z, (∀ x, P x → leR x y) ∧ ((∀ x, P x → leR x z) → leR y z)

open Function in
def fiber (d : ℕ) (p : OForm) (ρ σ : ℕ → M) (x : M) : Prop :=
  p.Realize M ρ (update (update (update σ d (zeroR M)) (d+1) (zeroR M)) (d+2) x)

open Function in
theorem realize_trim (ρ σ : ℕ → M) (d : ℕ) (p : OForm) (y z x : M) :
    (trim d p).Realize M ρ (update (update (update σ d y) (d+1) z) (d+2) x) ↔
    fiber d p ρ σ x := by
  unfold trim fiber
  rw [OForm.realize_substB _ _ (show OTerm.zero.noBVar = true by rfl),
      OForm.realize_substB _ _ (show OTerm.zero.noBVar = true by rfl)]
  have h1 : d+1 ≠ d+2 := by omega
  have h2 : d ≠ d+2 := by omega
  have h3 : d ≠ d+1 := by omega
  simp only [OTerm.eval, zeroR]
  rw [update_comm h1.symm, update_idem, update_comm h2.symm, update_comm h3.symm, update_idem]

open Function in
theorem realize_body (ρ σ : ℕ → M) (d : ℕ) (p : OForm) :
    (body d p).Realize M ρ σ ↔ SupProperty (fiber d p ρ σ) := by
  have hM : Nonempty M := ⟨zeroR M⟩
  have h1 : d ≠ d+2 := by omega
  have h2 : d+1 ≠ d+2 := by omega
  have h3 : d ≠ d+1 := by omega
  simp only [body, upper, realize_ex, realize_both, OForm.Realize, OTerm.eval,
    realize_trim, update_self, update_of_ne h1, update_of_ne h2, update_of_ne h3,
    exists_const_iff, hM, true_and, SupProperty, leR]

/-- Definable completeness with every finite tuple of parameters. -/
def DC (M : Type*) [L.Structure M] : Prop :=
  ∀ (n : ℕ) (φ : L.BoundedFormula Empty (n+1)) (v : Fin n → M),
    SupProperty (fun x => φ.Realize Empty.elim (Fin.snoc v x))

end Semantics
end TarskiDC
