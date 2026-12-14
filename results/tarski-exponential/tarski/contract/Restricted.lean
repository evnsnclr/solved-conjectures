import Fields

/-!
# The restricted exponential in the finite ordered field language

The exponential symbol denotes the original exponential on the open unit
interval and zero outside, including the two endpoints (BG Definition 4.7).
Changing its interpretation preserves closure of every full real substructure.
-/

open FirstOrder FirstOrder.Language OMA.TarskiH3
noncomputable section

namespace TarskiDC

/-- The ordered field with the exponential symbol restricted to the open unit interval. -/
@[instance_reducible] def restricted (K : Type) [Field K] [LinearOrder K] (e : K → K) : L.Structure K :=
  letI : Ring.CompatibleRing K := Ring.compatibleRingOfRing K
  letI : Language.order.Structure K := orderStructure K
  letI : Language.exp.Structure K := {
    funMap {n} f := match n, f with
      | _, .exp => fun x => if -1 < x 0 ∧ x 0 < 1 then e (x 0) else 0 }
  inferInstance

/-- Elementary equivalence in the language interpreted with restricted exponentiation. -/
def ReductEq (K : Type) [Field K] [LinearOrder K] (e : K → K) : Prop :=
  letI : L.Structure K := restricted K e
  letI : L.Structure ℝ := restricted ℝ Real.exp
  K ≅[L] ℝ

theorem restricted_agrees (K : Type) [Field K] [LinearOrder K] (e : K → K) :
    letI : L.Structure K := restricted K e
    Agrees K := by
  let : L.Structure K := restricted K e
  exact ⟨rfl, rfl, fun _ _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ => Iff.rfl⟩

theorem restricted_exp {K : Type} [Field K] [LinearOrder K] (e : K → K) (x : K) :
    letI : L.Structure K := restricted K e
    E x = if -1 < x ∧ x < 1 then e x else 0 := by
  rfl

/-- The same underlying carrier is closed under restricted exponentiation,
since it contains zero and is closed under the full real exponential. -/
def restrictedSub (S : L.Substructure ℝ) :
    letI : L.Structure ℝ := restricted ℝ Real.exp
    L.Substructure ℝ := by
  refine @Substructure.mk L ℝ (restricted ℝ Real.exp) S.carrier ?_
  intro n a x hx
  rcases a with a | (a | a)
  · exact S.fun_mem (Sum.inl a) x hx
  · cases a
    change (if -1 < x 0 ∧ x 0 < 1 then Real.exp (x 0) else 0) ∈ S.carrier
    split
    · exact S.fun_mem fExp x hx
    · exact S.fun_mem fZero Fin.elim0 (fun j => Fin.elim0 j)
  · exact Empty.elim a

/-- An injective map preserving all seven full interpretations also preserves
the restricted ones. Order reflection at both endpoints is essential. -/
theorem restrict_embed {K : Type} [Field K] [LinearOrder K] [IsOrderedRing K] {e : K → K}
    (S : L.Substructure ℝ) (f : S → K) (hinj : Function.Injective f)
    (h0 : ∀ z : S, z.val = 0 → f z = 0)
    (h1 : ∀ z : S, z.val = 1 → f z = 1)
    (hadd : ∀ x y z : S, z.val = x.val + y.val → f z = f x + f y)
    (hneg : ∀ x z : S, z.val = -x.val → f z = -f x)
    (hmul : ∀ x y z : S, z.val = x.val * y.val → f z = f x * f y)
    (hle : ∀ x y : S, x.val ≤ y.val ↔ f x ≤ f y)
    (hexp : ∀ x z : S, z.val = Real.exp x.val → f z = e (f x)) :
    letI : L.Structure K := restricted K e
    letI : L.Structure ℝ := restricted ℝ Real.exp
    ∃ g : (restrictedSub S) ↪[L] K, ∀ x : restrictedSub S, g x = f x := by
  let u : S := ⟨1, S.fun_mem fOne Fin.elim0 (fun i => Fin.elim0 i)⟩
  let v : S := ⟨-1, S.fun_mem fNeg (fun _ => 1) (fun _ => u.property)⟩
  have hu : f u = 1 := h1 u rfl
  have hv : f v = -1 := (hneg u v rfl).trans (congrArg Neg.neg hu)
  have window (x : S) : (-1 < x.val ∧ x.val < 1) ↔ (-1 < f x ∧ f x < 1) := by
    change (v.val < x.val ∧ x.val < u.val) ↔ _
    rw [← hv, ← hu]
    simp only [← not_le, hle]
  have hclip (x z : S)
      (hz : z.val = if -1 < x.val ∧ x.val < 1 then Real.exp x.val else 0) :
      f z = if -1 < f x ∧ f x < 1 then e (f x) else 0 := by
    by_cases hx : -1 < x.val ∧ x.val < 1
    · rw [if_pos hx] at hz
      rw [if_pos ((window x).mp hx)]
      exact hexp x z hz
    · rw [if_neg hx] at hz
      rw [if_neg (mt (window x).mpr hx)]
      exact h0 z hz
  let : L.Structure K := restricted K e
  let : L.Structure ℝ := restricted ℝ Real.exp
  refine ⟨{ toFun := f, inj' := hinj, map_fun' := ?_, map_rel' := ?_ }, fun _ => rfl⟩
  · intro n a x
    rcases a with a | (a | a)
    · cases a
      · exact hadd (x 0) (x 1) _ rfl
      · exact hmul (x 0) (x 1) _ rfl
      · exact hneg (x 0) _ rfl
      · exact h0 _ rfl
      · exact h1 _ rfl
    · cases a
      exact hclip (x 0) _ rfl
    · exact Empty.elim a
  · intro n a x
    rcases a with a | (a | a)
    · exact Empty.elim a
    · exact Empty.elim a
    · cases a
      exact (hle (x 0) (x 1)).symm

#print axioms restrict_embed

end TarskiDC
