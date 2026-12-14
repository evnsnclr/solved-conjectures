import Transfer
import FieldMaps
import PolynomialDiagram
import Square

/-! A sufficient purely algebraic witness question. The coefficients may
be any elements of the smaller model. There are no restrictions of
boundedness, regularity or independence on the tuple in the larger model. -/
open FirstOrder FirstOrder.Language OMA.TarskiH3 TarskiExponentialFunctionProblem
namespace TarskiDC

def ReflectEquations (T : L.Theory) : Prop :=
  ∀ (M N : Type) [L.Structure M] [L.Structure N]
    [Field M] [LinearOrder M] [IsOrderedRing M] [Field N] [LinearOrder N] [IsOrderedRing N],
    Agrees M → Agrees N → (M ⊨ T) → (N ⊨ T) →
    ∀ f : M →+* N, StrictMono f → (∀ x, f (E x) = E (f x)) →
      PolynomialBack E E f

def OrderedDC (T : L.Theory) : Prop :=
  ∀ (M : Type) [L.Structure M], (M ⊨ T) →
    ∃ (_ : Field M) (_ : LinearOrder M) (_ : IsOrderedRing M), Agrees M ∧ DC M

theorem copies_of_polynomial {M N : Type} [L.Structure M] [L.Structure N]
    [Field M] [LinearOrder M] [IsOrderedRing M] [Field N] [LinearOrder N] [IsOrderedRing N]
    (a : Agrees M) (b : Agrees N) (hD : DC N)
    (h : ∀ u : M →+* N, StrictMono u → (∀ x, u (E x) = E (u x)) → PolynomialBack E E u)
    (f : M ↪[L] N) : Copies f := by
  intro s
  obtain ⟨u,hu,hs,he⟩ := to_ring a b f
  obtain ⟨g,hg,h0,h1,ha,hneg,hmul,ho,hexp⟩ :=
    (h u hs he).partial hs (positive_square b hD) s
  refine ⟨g,?_,from_partial a b s g h0 h1 ha hneg hmul ho hexp⟩
  intro x hx
  rw [← hu] at hx ⊢
  exact hg x hx

theorem reflect_of_equations {T : L.Theory} (dc : OrderedDC T) (h : ReflectEquations T) :
    Reflects (ModelsOf T) := by
  intro M N m n hm hn f
  obtain ⟨_,_,_,a,_⟩ := dc M hm
  obtain ⟨_,_,_,b,hD⟩ := dc N hn
  exact copies_of_polynomial a b hD (h M N a b hm hn) f

theorem full_ordered : OrderedDC dcTheory := by
  intro M m h
  obtain ⟨f,o,i,a,_⟩ := field_exists (Theory.model_union_iff.mp h).1
  exact ⟨f,o,i,a,((dc_model_iff M).mp h).2⟩

theorem restricted_ordered : OrderedDC rTheory := by
  intro M m h
  obtain ⟨f,o,i,a,_,d⟩ := r_field_exists h
  exact ⟨f,o,i,a,d⟩

theorem of_restricted_equations (sc : RealSchanuelConjecture)
    (back : ReflectEquations rTheory) (hf : FullExtension) :
    (Language.orderedExpField.completeTheory ℝ).IsDecidable :=
  of_transfer sc (reflect_of_equations restricted_ordered back) hf

theorem of_equations (sc : RealSchanuelConjecture) (back : ReflectEquations dcTheory) :
    (Language.orderedExpField.completeTheory ℝ).IsDecidable :=
  of_full_reflection sc (reflect_of_equations full_ordered back)

#print axioms of_restricted_equations
#print axioms of_equations
end TarskiDC
