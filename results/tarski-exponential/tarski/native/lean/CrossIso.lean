import CrossComplete
import CrossReal

/-!
Reconstruct native structures from the explicit laws. All maps in
the conclusion are ordinary functions, so no structure from the
other toolchain occurs in the interface.
-/
noncomputable section
namespace TarskiCross.Raw
open ArchimedeanClass TarskiDC

variable {R : Type} {add mul : R → R → R} {zero one : R}
    {neg : R → R} {le : R → R → Prop} {e inv : R → R}
    (h : Raw R add mul zero one neg le e inv)

abbrev field : Field R :=
  letI : Add R := ⟨add⟩
  letI : Mul R := ⟨mul⟩
  letI : Zero R := ⟨zero⟩
  letI : One R := ⟨one⟩
  letI : Neg R := ⟨neg⟩
  letI : Inv R := ⟨inv⟩
  Field.ofMinimalAxioms R h.add_assoc h.zero_add h.neg_add h.mul_assoc h.mul_comm h.one_mul
    h.mul_inv h.inv_zero h.distrib ⟨zero,one,h.distinct⟩

abbrev order : LinearOrder R where
  le := le
  le_refl := h.refl
  le_trans := h.trans
  le_antisymm := h.antisymm
  le_total := h.total
  toDecidableLE := fun _ _ => Classical.propDecidable _

theorem ordered :
    letI := h.field
    letI := h.order
    IsOrderedRing R := by
  let := h.field
  let := h.order
  have hz : ZeroLEOneClass R := ⟨h.nonneg_one⟩
  have had : IsOrderedAddMonoid R := by
    constructor
    · intro a b hab c
      rw [add_comm a c, add_comm b c]
      exact h.add_le a b c hab
    · intro a b hab c
      exact h.add_le a b c hab
  exact IsOrderedRing.of_mul_nonneg h.mul_nonneg

theorem strict :
    letI := h.field
    letI := h.order
    IsStrictOrderedRing R := by
  let := h.field
  let := h.order
  have := h.ordered
  infer_instance

theorem cuts :
    letI := h.field
    letI := h.order
    Cuts R := by
  let := h.field
  let := h.order
  intro S hn hb
  obtain ⟨y,hy⟩ := hb
  obtain ⟨a,ha,hs⟩ := h.complete S hn ⟨y, fun _ hz => hy hz⟩
  refine ⟨a,ha,fun ε he => ?_⟩
  obtain ⟨z,hz,he'⟩ := hs ε he.not_ge
  exact ⟨z,hz,lt_of_not_ge he'⟩

theorem arch :
    letI := h.field
    letI := h.order
    Archimedean R := by
  let := h.field
  let := h.order
  have := h.ordered
  exact h.cuts.arch

theorem laws :
    letI := h.field
    letI := h.order
    ExpLaws e := by
  let := h.field
  let := h.order
  exact ⟨h.exp_zero, h.exp_add, fun x => lt_of_not_ge (h.exp_pos x),
    fun x y hxy => lt_of_not_ge (h.exp_inc x y hxy.not_ge),
    fun x hx => h.exp_onto x hx.not_ge, h.exp_tangent⟩

include h in
theorem iso :
    ∃ g : R → ℝ, (∀ x y, g x = g y → x = y) ∧ (∀ y, ∃ x, g x = y) ∧
      (∀ x y, g (add x y) = g x + g y) ∧ (∀ x y, g (mul x y) = g x * g y) ∧
      g zero = 0 ∧ g one = 1 ∧ (∀ x, g (neg x) = -g x) ∧ (∀ x y, le x y ↔ g x ≤ g y) ∧
      (∀ x, g (e x) = Real.exp (g x)) ∧ ∀ x, g (inv x) = (g x)⁻¹ := by
  let := h.field
  let := h.order
  have := h.ordered
  have := h.arch
  have hs := part_strict (R := R)
  exact ⟨stdPart, fun _ _ hxy => hs.injective hxy, h.cuts.onto,
    fun x y => stdPart_add (part_nonneg x) (part_nonneg y),
    fun x y => stdPart_mul (part_nonneg x) (part_nonneg y),
    stdPart_zero, stdPart_one, stdPart_neg, fun _ _ => hs.le_iff_le.symm,
    fun x => h.laws.standard (part_nonneg x), stdPart_inv⟩

end TarskiCross.Raw
#print axioms TarskiCross.Raw.iso
#print axioms TarskiCross.Raw.strict
