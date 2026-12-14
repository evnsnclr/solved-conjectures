/-!
The interface uses only Lean's core types and logic, with explicit
operations. Both toolchains can use this same definition.
-/
namespace TarskiCross

structure Raw (R : Type) (add mul : R → R → R) (zero one : R)
    (neg : R → R) (le : R → R → Prop) (e inv : R → R) : Prop where
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  neg_add : ∀ a, add (neg a) a = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  mul_inv : ∀ a, ¬ a = zero → mul a (inv a) = one
  inv_zero : inv zero = zero
  distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  distinct : ¬ zero = one
  refl : ∀ a, le a a
  trans : ∀ a b c, le a b → le b c → le a c
  antisymm : ∀ a b, le a b → le b a → a = b
  total : ∀ a b, le a b ∨ le b a
  add_le : ∀ a b c, le a b → le (add c a) (add c b)
  nonneg_one : le zero one
  mul_nonneg : ∀ a b, le zero a → le zero b → le zero (mul a b)
  complete : ∀ s : R → Prop, (∃ x, s x) → (∃ y, ∀ z, s z → le z y) →
    ∃ x, (∀ z, s z → le z x) ∧
      ∀ ε, ¬ le ε zero → ∃ z, s z ∧ ¬ le (add z ε) x
  exp_zero : e zero = one
  exp_add : ∀ a b, e (add a b) = mul (e a) (e b)
  exp_pos : ∀ a, ¬ le (e a) zero
  exp_inc : ∀ a b, ¬ le b a → ¬ le (e b) (e a)
  exp_onto : ∀ a, ¬ le a zero → ∃ b, e b = a
  exp_tangent : ∀ a, le (add one a) (e a)

end TarskiCross
