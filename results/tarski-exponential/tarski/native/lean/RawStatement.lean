import Init

/-! A first-order algebraic formulation of the real Schanuel predicate,
with no dependence on the layout of Mathlib algebra structures. -/
noncomputable section
namespace TarskiRaw

inductive Expr (n : Nat) : Type where
  | zero : Expr n
  | one : Expr n
  | var : Fin n → Expr n
  | add : Expr n → Expr n → Expr n
  | mul : Expr n → Expr n → Expr n
  | neg : Expr n → Expr n

variable {R : Type} (zero one : R) (add mul : R → R → R) (neg : R → R)

def eval {n : Nat} (p : Expr n) (v : Fin n → R) : R :=
  Expr.rec (motive := fun _ => R) zero one v
    (fun _ _ a b => add a b) (fun _ _ a b => mul a b) (fun _ a => neg a) p

def ofNat (m : Nat) : R := Nat.rec (motive := fun _ => R) zero (fun _ a => add a one) m

def ofInt (m : Int) : R :=
  Int.rec (motive := fun _ => R) (ofNat zero one add)
    (fun k => neg (ofNat zero one add (Nat.succ k))) m

def sum {n : Nat} (u : Fin n → R) : R :=
  Nat.rec (motive := fun k => (Fin k → R) → R) (fun _ => zero)
    (fun k s x => add (x ⟨0, Nat.succ_pos k⟩) (s (fun i => x (Fin.succ i)))) n u

def Statement (R : Type) (zero one : R) (add mul : R → R → R) (neg exp : R → R) : Prop :=
  ∀ (n : Nat) (x : Fin n → R),
    (∀ m : Fin n → Int,
      sum zero add (fun i => mul (ofInt zero one add neg (m i)) (x i)) = zero →
      ∀ i, m i = Int.ofNat 0) →
    ∃ v : Fin n → R, (∀ i, ∃ j, v i = x j ∨ v i = exp (x j)) ∧
      ∀ p : Expr n, eval zero one add mul neg p v = zero →
        ∀ w : Fin n → R, eval zero one add mul neg p w = zero

end TarskiRaw
