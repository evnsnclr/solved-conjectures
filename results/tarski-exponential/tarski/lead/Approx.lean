import LocalLift
import Concat

/-! Reduction of finite diagrams to real regular witnesses. The neighborhood
can enforce strict signs, and the zero ideal enforces all equalities. -/
noncomputable section
open FirstOrder FirstOrder.Language OMA.TarskiH3 TarskiLift TarskiExponentialFunctionProblem
open ArchimedeanClass MvPolynomial Filter
open scoped Topology
namespace TarskiDC

def RegularDensity : Prop :=
  ∀ {n : ℕ} (a : Fin n → ℝ) {s : Set (Fin n → ℝ)}, s ∈ 𝓝 a →
    ∃ x ∈ s, RegularTuple x ∧ ∀ p : MvPolynomial (Coordinates n n) ℚ,
      aeval (graph Real.exp id a) p = 0 → aeval (graph Real.exp id x) p = 0

variable {K : Type} [L.Structure K] [Field K] [LinearOrder K] [IsOrderedRing K]
  {n : ℕ} (hA : Agrees K) (hE : ExpLaws (E : K → K)) (hD : DC K) (hR : FullResidue K)

include hA hE hD hR in
theorem tuple_in_field (sc : RealSchanuelConjecture) (den : RegularDensity) (a : Fin n → ℝ) :
    ∃ v : Fin n → K, (∀ i j, a i ≤ a j ↔ v i ≤ v j) ∧
      ∀ p : MvPolynomial (Coordinates n n) ℚ,
        aeval (graph Real.exp id a) p = 0 → aeval (graph E id v) p = 0 := by
  let s := {x : Fin n → ℝ | ∀ i j, a i < a j → x i < x j}
  have hs : s ∈ 𝓝 a := by
    change ∀ᶠ x in 𝓝 a, ∀ i j, a i < a j → x i < x j
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    by_cases h : a i < a j
    · have hop : IsOpen {x : Fin n → ℝ | x i < x j} :=
        isOpen_lt (continuous_apply i) (continuous_apply j)
      filter_upwards [hop.mem_nhds (show a ∈ {x : Fin n → ℝ | x i < x j} from h)]
      exact fun _ hx _ => hx
    · exact Eventually.of_forall fun _ h' => (h h').elim
  obtain ⟨x,hx,⟨P,hp,hr⟩,hpres⟩ := den a hs
  obtain ⟨z,⟨hz,hsz,hb⟩,_⟩ := lift_regular hA hE hD hR sc id Function.injective_id P
    (graph Real.exp id x) hp hr (fun _ => rfl)
  let v (i : Fin n) := z (.inl i)
  have hgraph : graph E id v = z := by
    funext i
    cases i with
    | inl j => rfl
    | inr j => exact (hz j).symm
  have hzero (p : MvPolynomial (Coordinates n n) ℚ) (h : aeval (graph Real.exp id a) p = 0) :
      aeval (graph E id v) p = 0 := by
    rw [hgraph]
    apply (boundedField_iff z hb.coord).mp hb
    rw [hsz]
    exact hpres p h
  have hl {i j} (h : a i < a j) : v i < v j := by
    by_contra! hn
    have hst := stdPart_monotoneOn (hb.coord (.inl j)) (hb.coord (.inl i)) hn
    have h1 : stdPart (z (.inl j)) = x j := congrFun hsz (.inl j)
    have h2 : stdPart (z (.inl i)) = x i := congrFun hsz (.inl i)
    rw [h1,h2] at hst
    exact (hx i j h).not_ge hst
  refine ⟨v,fun i j => ⟨fun h => ?_,fun h => le_of_not_gt (fun hh => (hl hh).not_ge h)⟩, hzero⟩
  rcases h.eq_or_lt with h | h
  · have hsub := hzero (X (.inl i) - X (.inl j)) (by simp [graph,h])
    exact le_of_eq (sub_eq_zero.mp (by simpa [graph] using hsub))
  · exact (hl h).le
end TarskiDC
