import Scheme
import Mathlib.ModelTheory.Algebra.Field.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! A finite ordered exponential field base. Along with the field axioms
we explicitly include positivity, strict increase and surjectivity onto
the positive cone, as used in BG Proposition 4.10. The tangent inequality
and exponential law give the alternative to a derivative axiom in BG 4.6. -/

open FirstOrder FirstOrder.Language OMA.TarskiH3

namespace TarskiDC

def incl : Language.ring →ᴸ L := LHom.sumInl

local infixr:52 " ⋏ " => TarskiDC.both

def ltF (x y : OTerm) : OForm := .imp (.le y x) .bot

def core : OForm :=
  let x := OTerm.bvar 0
  let y := OTerm.bvar 1
  let z := OTerm.bvar 2
  .all 0 (.all 1 (.all 2 (
    OForm.le x x ⋏
    OForm.imp (.le x y) (.imp (.le y x) (.eq x y)) ⋏
    OForm.imp (.le x y) (.imp (.le y z) (.le x z)) ⋏
    OForm.imp (ltF y x) (.le y x) ⋏
    OForm.imp (.le x y) (.le (.add z x) (.add z y)) ⋏
    OForm.le .zero .one ⋏
    OForm.imp (.le .zero x) (.imp (.le .zero y) (.le .zero (.mul x y))) ⋏
    OForm.eq (.exp .zero) .one ⋏
    OForm.eq (.exp (.add x y)) (.mul (.exp x) (.exp y)) ⋏
    ltF .zero (.exp x) ⋏
    OForm.imp (ltF x y) (ltF (.exp x) (.exp y)) ⋏
    OForm.imp (ltF .zero x) (ex 3 (.eq (.exp (.bvar 3)) x)) ⋏
    OForm.le (.add .one x) (.exp x))))

def coreSentence : L.Sentence := toBF core (k := 0) (by decide)
def base : L.Theory := insert coreSentence (incl.onTheory Theory.field)

theorem base_finite : base.Finite := by
  let f : Fin 9 → FirstOrder.Field.FieldAxiom :=
    ![.addAssoc, .zeroAdd, .negAddCancel, .mulAssoc, .mulComm, .oneMul,
      .existsInv, .leftDistrib, .existsPairNE]
  have h : Function.Surjective f := by
    intro a
    cases a
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩
    · exact ⟨4, rfl⟩
    · exact ⟨5, rfl⟩
    · exact ⟨6, rfl⟩
    · exact ⟨7, rfl⟩
    · exact ⟨8, rfl⟩
  have : Finite FirstOrder.Field.FieldAxiom := Finite.of_surjective f h
  exact ((Set.finite_range FirstOrder.Field.FieldAxiom.toSentence).image incl.onSentence).insert _

variable {M : Type*} [L.Structure M]

def plus (x y : M) : M := Structure.funMap (L := L) fAdd ![x,y]
def times (x y : M) : M := Structure.funMap (L := L) fMul ![x,y]
def oneR (M : Type*) [L.Structure M] : M := Structure.funMap (L := L) fOne Fin.elim0
def E (x : M) : M := Structure.funMap (L := L) fExp ![x]
def ltR (x y : M) := ¬leR y x

def Laws (M : Type*) [L.Structure M] : Prop :=
  ∀ x y z : M,
    leR x x ∧
    (leR x y → leR y x → x = y) ∧
    (leR x y → leR y z → leR x z) ∧
    (ltR y x → leR y x) ∧
    (leR x y → leR (plus z x) (plus z y)) ∧
    leR (zeroR M) (oneR M) ∧
    (leR (zeroR M) x → leR (zeroR M) y → leR (zeroR M) (times x y)) ∧
    E (zeroR M) = oneR M ∧
    E (plus x y) = times (E x) (E y) ∧
    ltR (zeroR M) (E x) ∧
    (ltR x y → ltR (E x) (E y)) ∧
    (ltR (zeroR M) x → ∃ y, E y = x) ∧
    leR (plus (oneR M) x) (E x)

theorem core_iff (M : Type*) [L.Structure M] : M ⊨ coreSentence ↔ Laws M := by
  rw [coreSentence, toSent_realize (fun _ => zeroR M) (fun _ => zeroR M)]
  simp only [core, realize_both, realize_ex, ltF, OForm.Realize, OTerm.eval,
    Function.update_self, Function.update_of_ne (by decide : (0 : ℕ) ≠ 3),
    Function.update_of_ne (by decide : (0 : ℕ) ≠ 2),
    Function.update_of_ne (by decide : (0 : ℕ) ≠ 1),
    Function.update_of_ne (by decide : (1 : ℕ) ≠ 2)]
  rfl

theorem laws_real : Laws ℝ := by
  intro x y z
  change x ≤ x ∧ (x ≤ y → y ≤ x → x = y) ∧ (x ≤ y → y ≤ z → x ≤ z) ∧
    (¬ x ≤ y → y ≤ x) ∧ (x ≤ y → z + x ≤ z + y) ∧ (0:ℝ) ≤ 1 ∧
    (0 ≤ x → 0 ≤ y → 0 ≤ x*y) ∧ Real.exp 0 = 1 ∧
    Real.exp (x+y) = Real.exp x * Real.exp y ∧ ¬ Real.exp x ≤ 0 ∧
    (¬ y ≤ x → ¬ Real.exp y ≤ Real.exp x) ∧
    (¬ x ≤ 0 → ∃ y, Real.exp y = x) ∧ 1+x ≤ Real.exp x
  exact ⟨le_rfl, le_antisymm, le_trans, fun h => le_of_not_ge h,
    fun h => add_le_add_right h z, zero_le_one, fun hx hy => mul_nonneg hx hy,
    Real.exp_zero, Real.exp_add x y, not_le.mpr (Real.exp_pos x),
    fun h => not_le.mpr (Real.exp_lt_exp.mpr (not_le.mp h)),
    fun h => ⟨Real.log x, Real.exp_log (not_le.mp h)⟩,
    by rw [add_comm]; exact Real.add_one_le_exp x⟩

theorem base_iff (M : Type*) [L.Structure M] :
    M ⊨ base ↔ Laws M ∧ M ⊨ incl.onTheory Theory.field := by
  simp only [base, Theory.model_iff, Set.mem_insert_iff, or_imp, forall_and, forall_eq,
    core_iff]

theorem base_real : ℝ ⊨ base := by
  refine (base_iff ℝ).mpr ⟨laws_real, ?_⟩
  unfold incl
  rw [LHom.onTheory_model]
  infer_instance

end TarskiDC
