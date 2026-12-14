import Density
import Primitive
import Rigidity
import Projection

/-!
# What the geometry must supply

All polynomials are allowed. The only hypothesis used in deriving the
obstruction to a model, beyond bijectivity, is weak Bombieri–Lang over ℚ.
ClosedBL supplies this input in the standalone build.
-/

open Filter MvPolynomial
namespace MO21003

def AlternatePoint (f : Binary) : Prop :=
  ∃ r s : PlaneField, MvPolynomial.aeval ![r,s] f = algebraMap Binary PlaneField f ∧
    (r,s) ≠ (algebraMap Binary PlaneField (X 0), algebraMap Binary PlaneField (X 1))

theorem no_model (bl : WeakBombieriLangRat) {f : Binary}
    (hf : Function.Bijective (atPair f)) {a b : ℚ} (hab : a ≠ b) :
    ¬ HasModel f (cover a b 4) := by
  intro hm
  obtain ⟨H, hn, hH⟩ := equation_of_model bl hm
  choose z hz using hf.2
  let p := fun t => z (ev t (cover a b 4))
  refine hn (inverse_dense f _ (cover_tendsto hab (by decide : 0 < 4))
    (no_fourth_lift hf.1 hab) (fun t => (p t).1) (fun t => (p t).2)
    (Eventually.of_forall fun _ => hz _) H ?_)
  filter_upwards [hH] with t ht
  exact ht (p t) (hz _)

theorem necessary (bl : WeakBombieriLangRat) {f : Binary}
    (hf : Function.Bijective (atPair f)) :
    (∀ c : ℚ, f ≠ C c) ∧ Primitive f ∧ ¬ AlternatePoint f ∧
      ∀ a b : ℚ, a ≠ b → ¬ HasModel f (cover a b 4) := by
  refine ⟨?_, primitive_of_surjective f hf.2, ?_, fun _ _ hab => no_model bl hf hab⟩
  · rintro c rfl
    obtain ⟨p,hp⟩ := hf.2 (c + 1)
    simp [atPair] at hp
  · rintro ⟨r,s,he,hne⟩
    exact hne (generic_rigidity hf.1 he)

/-- The geometric dichotomy. There is no assumption about the rational
points of this polynomial in either of the two premises. -/
def PencilGeometry : Prop :=
  ∀ f : Binary, (∀ c : ℚ, f ≠ C c) → Primitive f →
    AlternatePoint f ∨ ∃ a b : ℚ, a ≠ b ∧ HasModel f (cover a b 4)

theorem reduction (bl : WeakBombieriLangRat) (geom : PencilGeometry) :
    ¬ (∃ f : MvPolynomial (Fin 2) ℚ,
      Function.Bijective (fun xy : ℚ × ℚ => MvPolynomial.eval ![xy.1, xy.2] f)) := by
  rintro ⟨f,hf⟩
  obtain ⟨hc,hp,hq,hm⟩ := necessary bl (f := f) hf
  obtain ⟨a,b,hab,h⟩ := (geom f hc hp).resolve_left hq
  exact hm a b hab h

end MO21003

#print axioms MO21003.reduction
