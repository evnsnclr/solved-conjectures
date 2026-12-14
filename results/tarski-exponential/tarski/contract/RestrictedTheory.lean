import RestrictedDC

/-!
# An algebraic restricted exponential theory

The local addition law and the zero extension are those of Berarducci and
Gallinaro, arXiv:2603.08365v3, Definition 4.7. We include the tangent
inequality, positivity and strict increase on the open interval explicitly.
Definition 4.8 in the paper uses the derivative identity. The algebraic axioms
here are enough to verify the reduct of a model of the full theory.
-/

open FirstOrder FirstOrder.Language OMA.TarskiH3
noncomputable section

namespace TarskiDC

local infixr:52 " ⋏ " => TarskiDC.both

def inWindow (x : OTerm) : OForm := ltF (.neg .one) x ⋏ ltF x .one

/-- The ordered ring axioms and the local exponential laws as one sentence. -/
def rCore : OForm :=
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
    OForm.imp (.imp (inWindow x) .bot) (.eq (.exp x) .zero) ⋏
    OForm.imp (inWindow x) (ltF .zero (.exp x)) ⋏
    OForm.imp (inWindow x) (.le (.add .one x) (.exp x)) ⋏
    OForm.imp (inWindow x) (.imp (inWindow y) (.imp (inWindow (.add x y))
      (.eq (.exp (.add x y)) (.mul (.exp x) (.exp y))))) ⋏
    OForm.imp (inWindow x) (.imp (inWindow y) (.imp (ltF x y) (ltF (.exp x) (.exp y)))))))

def rCoreSentence : L.Sentence := toBF rCore (k := 0) (by decide)

def rBase : L.Theory := insert rCoreSentence (incl.onTheory Theory.field)

/-- Field axioms, local laws and the complete parameterized supremum scheme,
all evaluated in the restricted language. -/
def rTheory : L.Theory := rBase ∪ scheme

variable {M : Type*} [L.Structure M]

def windowR (x : M) : Prop :=
  ltR (Structure.funMap (L := L) fNeg ![oneR M]) x ∧ ltR x (oneR M)

def RLaws (M : Type*) [L.Structure M] : Prop :=
  ∀ x y z : M,
    leR x x ∧
    (leR x y → leR y x → x = y) ∧
    (leR x y → leR y z → leR x z) ∧
    (ltR y x → leR y x) ∧
    (leR x y → leR (plus z x) (plus z y)) ∧
    leR (zeroR M) (oneR M) ∧
    (leR (zeroR M) x → leR (zeroR M) y → leR (zeroR M) (times x y)) ∧
    E (zeroR M) = oneR M ∧
    (¬ windowR x → E x = zeroR M) ∧
    (windowR x → ltR (zeroR M) (E x)) ∧
    (windowR x → leR (plus (oneR M) x) (E x)) ∧
    (windowR x → windowR y → windowR (plus x y) → E (plus x y) = times (E x) (E y)) ∧
    (windowR x → windowR y → ltR x y → ltR (E x) (E y))

theorem rCore_iff (M : Type*) [L.Structure M] : M ⊨ rCoreSentence ↔ RLaws M := by
  rw [rCoreSentence, toSent_realize (fun _ => zeroR M) (fun _ => zeroR M)]
  simp only [rCore, inWindow, realize_both, ltF, OForm.Realize, OTerm.eval,
    Function.update_self, Function.update_of_ne (by decide : (0 : ℕ) ≠ 2),
    Function.update_of_ne (by decide : (0 : ℕ) ≠ 1),
    Function.update_of_ne (by decide : (1 : ℕ) ≠ 2)]
  rfl

theorem rBase_iff (M : Type*) [L.Structure M] :
    M ⊨ rBase ↔ RLaws M ∧ M ⊨ incl.onTheory Theory.field := by
  simp only [rBase, Theory.model_iff, Set.mem_insert_iff, or_imp, forall_and, forall_eq,
    rCore_iff]

theorem rTheory_iff (M : Type*) [L.Structure M] :
    M ⊨ rTheory ↔ (RLaws M ∧ M ⊨ incl.onTheory Theory.field) ∧ DC M := by
  rw [rTheory, Theory.model_union_iff, rBase_iff, scheme_iff]

section Algebra
variable {K : Type*} [Field K] [LinearOrder K]

/-- Algebraic hypotheses for the local exponential. Both endpoints lie outside. -/
structure RExpLaws (F : K → K) : Prop where
  zero : F 0 = 1
  outside : ∀ x, ¬ (-1 < x ∧ x < 1) → F x = 0
  pos : ∀ x, (-1 < x ∧ x < 1) → 0 < F x
  tangent : ∀ x, (-1 < x ∧ x < 1) → 1 + x ≤ F x
  add : ∀ x y, (-1 < x ∧ x < 1) → (-1 < y ∧ y < 1) →
    (-1 < x+y ∧ x+y < 1) → F (x+y) = F x * F y
  inc : ∀ x y, (-1 < x ∧ x < 1) → (-1 < y ∧ y < 1) → x < y → F x < F y

theorem ExpLaws.restrict [IsOrderedRing K] {F : K → K} (h : ExpLaws F) :
    RExpLaws (fun x => if -1 < x ∧ x < 1 then F x else 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [h.zero]
  · intro x hx
    exact if_neg hx
  · intro x hx
    rw [if_pos hx]
    exact h.pos x
  · intro x hx
    rw [if_pos hx]
    exact h.tangent x
  · intro x y hx hy hxy
    rw [if_pos hxy, if_pos hx, if_pos hy]
    exact h.add x y
  · intro x y hx hy hxy
    rw [if_pos hx, if_pos hy]
    exact h.inc hxy

end Algebra

theorem r_exp_laws [Field M] [LinearOrder M] (ha : Agrees M) (h : RLaws M) :
    RExpLaws (E : M → M) := by
  simp only [RLaws, windowR, ltR, ha.le, ha.zero, ha.one, ha.add, ha.neg, ha.mul, not_le] at h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨_,_,_,_,_,_,_,h0,_⟩ := h 0 0 0
    exact h0
  · intro x
    obtain ⟨_,_,_,_,_,_,_,_,ho,_⟩ := h x 0 0
    exact ho
  · intro x
    obtain ⟨_,_,_,_,_,_,_,_,_,hp,_⟩ := h x 0 0
    exact hp
  · intro x
    obtain ⟨_,_,_,_,_,_,_,_,_,_,ht,_⟩ := h x 0 0
    exact ht
  · intro x y
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,had,_⟩ := h x y 0
    exact had
  · intro x y
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,hi⟩ := h x y 0
    exact hi

theorem r_laws [Field M] [LinearOrder M] [IsOrderedRing M] (ha : Agrees M)
    (he : RExpLaws (E : M → M)) : RLaws M := by
  simp only [RLaws, windowR, ltR, ha.le, ha.zero, ha.one, ha.add, ha.neg, ha.mul, not_le]
  intro x y z
  exact ⟨le_rfl, le_antisymm, le_trans, fun h => h.le, fun h => add_le_add_right h z,
    zero_le_one, fun hx hy => mul_nonneg hx hy, he.zero, he.outside x, he.pos x,
    he.tangent x, he.add x y, he.inc x y⟩

@[instance_reducible] private def orderOfRLaws (h : RLaws M) : LinearOrder M where
  le := leR
  le_refl x := (h x x x).1
  le_trans x y z := (h x y z).2.2.1
  le_antisymm x y := (h x y x).2.1
  le_total x y := or_iff_not_imp_left.mpr (h x y x).2.2.2.1
  toDecidableLE := fun _ _ => Classical.propDecidable _

/-- Recover a compatible ordered field, all local exponential laws, and DC
from a model of the restricted sentences, including a possible ultrapower. -/
theorem r_field_exists (hm : M ⊨ rTheory) :
    ∃ (_ : Field M) (_ : LinearOrder M) (_ : IsOrderedRing M),
      Agrees M ∧ RExpLaws (E : M → M) ∧ DC M := by
  obtain ⟨⟨h,hf⟩,hd⟩ := (rTheory_iff M).mp hm
  let : Language.ring.Structure M := incl.reduct M
  have : M ⊨ Theory.field := (incl.onTheory_model (M := M) Theory.field).mp hf
  let : Field M := FirstOrder.Field.fieldOfModelField M
  let : LinearOrder M := orderOfRLaws h
  have ha : Agrees M := ⟨rfl,rfl,fun _ _ => rfl,fun _ => rfl,fun _ _ => rfl,fun _ _ => Iff.rfl⟩
  have hz : ZeroLEOneClass M := ⟨(h 0 0 0).2.2.2.2.2.1⟩
  have had : IsOrderedAddMonoid M := by
    constructor
    · intro x y hxy z
      rw [add_comm x z, add_comm y z]
      exact (h x y z).2.2.2.2.1 hxy
    · intro x y hxy z
      exact (h x y z).2.2.2.2.1 hxy
  have hor := IsOrderedRing.of_mul_nonneg (R := M) fun x y => (h x y 0).2.2.2.2.2.2.1
  exact ⟨inferInstance, inferInstance, hor, ha, r_exp_laws ha h, hd⟩

/-- Restricting a full exponential gives a model of the local theory. -/
theorem reduct_model {K : Type} [L.Structure K] [Field K] [LinearOrder K] [IsOrderedRing K]
    (ha : Agrees K) (he : ExpLaws (E : K → K)) (hd : DC K) :
    let e : K → K := E
    letI : L.Structure K := restricted K e
    K ⊨ rTheory := by
  let e : K → K := E
  have hd' := restricted_dc ha hd
  have he' := he.restrict
  let : L.Structure K := restricted K e
  refine (rTheory_iff K).mpr ⟨⟨r_laws (restricted_agrees K e) he', ?_⟩, hd'⟩
  let : Ring.CompatibleRing K := Ring.compatibleRingOfRing K
  unfold incl
  rw [LHom.onTheory_model]
  infer_instance

theorem reduct_model_real :
    letI : L.Structure ℝ := restricted ℝ Real.exp
    ℝ ⊨ rTheory := by
  have ha : Agrees ℝ :=
    ⟨rfl, rfl, fun _ _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ => Iff.rfl⟩
  exact reduct_model ha (exp_laws ha ((base_iff ℝ).mp base_real).1) dc_real

#print axioms r_field_exists
#print axioms reduct_model
#print axioms reduct_model_real

end TarskiDC
