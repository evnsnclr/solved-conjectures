import Cuts
import DefTerms

/-! Definable completeness supplies square roots over either of the
two algebraic theories. This permits strict order to be encoded by equations. -/
open FirstOrder FirstOrder.Language OMA.TarskiH3 Filter
open scoped Topology

namespace TarskiDC
variable {K : Type} [L.Structure K] [Field K] [LinearOrder K] [IsOrderedRing K]

theorem positive_square (a : Agrees K) (dc : DC K) (x : K) (h : 0 < x) :
    ∃ y : K, y^2 = x := by
  let : TopologicalSpace K := Preorder.topology K
  let : OrderTopology K := ⟨rfl⟩
  let s := {y : K | y*y ≤ x}
  have ds : (Set.univ : Set K).Definable₁ L s :=
    Defs.le a (Defs.mul a (Defs.var (0 : Fin 1)) (Defs.var (0 : Fin 1))) (Defs.const x)
  have h0 : (0 : K) ∈ s := by simpa [s] using h.le
  have hb : BddAbove s := by
    refine ⟨x+1,?_⟩
    intro y hy
    change y*y ≤ x at hy
    nlinarith [sq_nonneg (y - 1/2)]
  obtain ⟨b,hs⟩ := definable_lub a dc ds ⟨0,h0⟩ hb
  have hbn : 0 ≤ b := hs.1 h0
  have hc : Continuous (fun t : K => t*t) := continuous_id.mul continuous_id
  refine ⟨b, ?_⟩
  rw [sq]
  apply le_antisymm
  · by_contra! hx
    have hbp : 0 < b := hbn.lt_of_ne (by intro he; rw [← he,zero_mul] at hx; exact h.not_gt hx)
    have ho : IsOpen {t : K | 0 < t ∧ x < t*t} :=
      isOpen_Ioi.inter (isOpen_lt continuous_const hc)
    have ha : ∀ᶠ y in 𝓝[<] b, 0 < y ∧ x < y*y :=
      mem_nhdsWithin_of_mem_nhds (ho.mem_nhds ⟨hbp,hx⟩)
    obtain ⟨y,⟨hy,hy'⟩,hyb⟩ := (ha.and self_mem_nhdsWithin).exists
    apply (not_le_of_gt (show y < b from hyb))
    apply hs.2
    intro z hz
    exact le_of_not_gt fun e => hy'.not_ge ((mul_self_le_mul_self hy.le e.le).trans hz)
  · by_contra! hx
    have ho : IsOpen {t : K | t*t < x} := isOpen_lt hc continuous_const
    have ha : ∀ᶠ y in 𝓝[>] b, y*y < x :=
      mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hx)
    obtain ⟨y,hy,hyb⟩ := (ha.and self_mem_nhdsWithin).exists
    exact (not_le_of_gt (show b < y from hyb)) (hs.1 hy.le)

#print axioms positive_square
end TarskiDC
