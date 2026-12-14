import SignedPass
import SignedProjection
import SignedWide

/-! Descent step for regular roots with any positive number of permitted
exponential slots. Only boundedness of regular roots of the current
complexity and descent at lower complexity remain as hypotheses. -/
namespace TarskiDC.Reg.Signed
open FirstOrder FirstOrder.Language OMA.TarskiH3

theorem bounded_step {l : ℕ} (hl : 0 < l) (ih : Below l) (hb : BoundedAt l) :
    Below (l + 1) := by
  intro M K _ _ _ _ _ _ _ _ f h n s hs x hx
  by_cases hlo : slots s < l
  · exact ih h s hlo x hx
  have hsl : slots s = l := by omega
  obtain ⟨p⟩ := projection_exists (hsl.symm ▸ hl : 0 < slots s) hx
  obtain ⟨u,hu,hreg⟩ := p.active
  have hu' : slots u ≤ l := (hu.trans hsl).le
  have hwide := bounded_wide h hb hu' hreg p.k
  have hbnd := hb h u p.y hu' hreg
  obtain ⟨z,hz⟩ := descend_transversal h ih (p.fewer.trans_eq hsl)
    p.clean p.coord p.regular p.positive p.mem p.zero hwide hbnd
  exact ⟨z ∘ p.ι, (congrArg (fun y => y ∘ p.ι) hz).trans p.lift⟩

end TarskiDC.Reg.Signed
#print axioms TarskiDC.Reg.Signed.bounded_step
