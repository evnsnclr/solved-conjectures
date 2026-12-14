import Approx
import Diagram
import Restricted

/-! Realizing finite parts of the diagram and using an embedding for
the unrestricted language also for the exponential on the open unit interval. -/
noncomputable section
open FirstOrder FirstOrder.Language OMA.TarskiH3 TarskiLift TarskiExponentialFunctionProblem
open MvPolynomial
namespace TarskiDC

variable {K : Type} [L.Structure K] [Field K] [LinearOrder K] [IsOrderedRing K]
  (hA : Agrees K) (hE : ExpLaws (E : K → K)) (hD : DC K) (hR : FullResidue K)

include hA hE hD hR in
theorem finite_part (sc : RealSchanuelConjecture) (den : RegularDensity) (s : Finset ℝ) :
    ∃ f : ℝ → K, Partial K E ↑s f := by
  classical
  let n := Fintype.card s
  let e : s ≃ Fin n := Fintype.equivFin s
  let a (i : Fin n) : ℝ := (e.symm i).val
  obtain ⟨v, ho, hp⟩ := tuple_in_field hA hE hD hR sc den a
  let t (i : Fin n) : MvPolynomial (Coordinates n n) ℚ := X (.inl i)
  let w (i : Fin n) : MvPolynomial (Coordinates n n) ℚ := X (.inr i)
  let f (x : ℝ) : K := if h : x ∈ s then v (e ⟨x,h⟩) else 0
  have index (x) (hx : x ∈ (↑s : Set ℝ)) : ∃ i, a i = x ∧ v i = f x :=
    ⟨e ⟨x,hx⟩, by simp [a], by simp [f,show x ∈ s from hx]⟩
  refine ⟨f,?_,?_,?_,?_,?_,?_,?_⟩
  · intro z hz he
    obtain ⟨k,hk,hk'⟩ := index z hz
    rw [← hk']
    simpa [graph,t] using hp (t k) (by simp [graph,t,hk,he])
  · intro z hz he
    obtain ⟨k,hk,hk'⟩ := index z hz
    rw [← hk']
    simpa [graph,t,sub_eq_zero] using hp (t k - 1) (by simp [graph,t,hk,he])
  · intro x hx y hy z hz he
    obtain ⟨i,hi,hi'⟩ := index x hx
    obtain ⟨j,hj,hj'⟩ := index y hy
    obtain ⟨k,hk,hk'⟩ := index z hz
    rw [← hk',← hj',← hi']
    simpa [graph,t,sub_eq_zero] using hp (t k - (t i + t j)) (by simp [graph,t,hi,hj,hk,he])
  · intro x hx z hz he
    obtain ⟨i,hi,hi'⟩ := index x hx
    obtain ⟨k,hk,hk'⟩ := index z hz
    rw [← hk',← hi']
    apply eq_neg_of_add_eq_zero_left
    simpa [graph,t] using hp (t k + t i) (by simp [graph,t,hi,hk,he])
  · intro x hx y hy z hz he
    obtain ⟨i,hi,hi'⟩ := index x hx
    obtain ⟨j,hj,hj'⟩ := index y hy
    obtain ⟨k,hk,hk'⟩ := index z hz
    rw [← hk',← hj',← hi']
    simpa [graph,t,sub_eq_zero] using hp (t k - t i * t j) (by simp [graph,t,hi,hj,hk,he])
  · intro x hx y hy
    obtain ⟨i,hi,hi'⟩ := index x hx
    obtain ⟨j,hj,hj'⟩ := index y hy
    simpa only [hi,hj,hi',hj'] using ho i j
  · intro x hx z hz he
    obtain ⟨i,hi,hi'⟩ := index x hx
    obtain ⟨k,hk,hk'⟩ := index z hz
    rw [← hk',← hi']
    simpa [graph,t,w,sub_eq_zero] using hp (t k - w i) (by simp [graph,t,w,hi,hk,he])

def ReductEmb (K : Type) [Field K] [LinearOrder K] (e : K → K) : Prop :=
  letI : L.Structure K := restricted K e
  letI : L.Structure ℝ := restricted ℝ Real.exp
  Nonempty (ℝ ↪[L] K)

omit [L.Structure K] in
theorem restrict_total {e : K → K} {f : ℝ → K} (h : Partial K e Set.univ f) :
    ReductEmb K e := by
  obtain ⟨h0,h1,ha,hn,hm,ho,he⟩ := h
  have hinj : Function.Injective f := fun x y hxy =>
    le_antisymm ((ho x trivial y trivial).mpr hxy.le) ((ho y trivial x trivial).mpr hxy.ge)
  let S : L.Substructure ℝ := ⊤
  have hh := restrict_embed (e := e) S (fun x => f x.val) (hinj.comp Subtype.val_injective)
    (fun z => h0 _ trivial) (fun z => h1 _ trivial)
    (fun x y z => ha _ trivial _ trivial _ trivial)
    (fun x z => hn _ trivial _ trivial) (fun x y z => hm _ trivial _ trivial _ trivial)
    (fun x y => ho _ trivial _ trivial) (fun x z => he _ trivial _ trivial)
  let : L.Structure K := restricted K e
  let : L.Structure ℝ := restricted ℝ Real.exp
  obtain ⟨g,_⟩ := hh
  have htop : restrictedSub S = (⊤ : L.Substructure ℝ) := by ext; rfl
  rw [htop] at g
  exact ⟨g.comp (Substructure.topEquiv.symm.toEmbedding)⟩

#print axioms finite_part
#print axioms restrict_total
end TarskiDC
