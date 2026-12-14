import RawSignature
import RawTransport
import CrossIso
import RawEquivalence

/-! Return from the operation-level statement to FC's actual real field. -/
namespace TarskiCross
open TarskiExponentialFunctionProblem

theorem from_source (h : Source) : RealSchanuelConjecture := by
  obtain ⟨R,add,mul,zero,one,neg,le,e,inv,laws,sc⟩ := h
  obtain ⟨g,inj,surj,ga,gm,g0,g1,gn,_,ge,_⟩ := laws.iso
  exact TarskiRaw.iff_statement.mpr (TarskiRaw.transfer g g0 g1 ga gm gn inj surj ge sc)

end TarskiCross
#print axioms TarskiCross.from_source
