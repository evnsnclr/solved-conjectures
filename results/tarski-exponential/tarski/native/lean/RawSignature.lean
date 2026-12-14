import RawStatement
import CrossRaw

/-!
A complete ordered exponential field on a type carrying the integer
expression statement. There are no Mathlib operations or typeclass
instances in this definition. The proof of this proposition is the
only interface with the separately named Schanuel proof terms.
-/
def TarskiCross.Source : Prop :=
  ∃ (R : Type) (add mul : R → R → R) (zero one : R)
    (neg : R → R) (le : R → R → Prop) (e inv : R → R),
    TarskiCross.Raw R add mul zero one neg le e inv ∧ TarskiRaw.Statement R zero one add mul neg e
