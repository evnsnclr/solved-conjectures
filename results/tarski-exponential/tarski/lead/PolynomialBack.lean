import OrderedPoly
import RankValuation

/-!
There are no new elements algebraic over a definably complete ordered
subfield in a definably complete ordered extension. If the minimal degree
counterexample has no root below, orient it to be positive there. Its
nonpositive minimum upstairs occurs at a zero of its derivative.
-/
noncomputable section
open FirstOrder FirstOrder.Language OMA.TarskiH3 Polynomial
namespace TarskiDC.Reg
variable {M K : Type} [Field M] [LinearOrder M] [IsOrderedRing M]
    [Field K] [LinearOrder K] [IsOrderedRing K]

theorem algebraic_hull [Algebra M K] (hf : StrictMono (algebraMap M K)) {x : K}
    (hx : IsAlgebraic M x) : Rank.Hull M x := by
  let D : IntermediateField M K := ⊤
  let b : D := ⟨x,IntermediateField.mem_top⟩
  have ha : IsAlgebraic M b := (isAlgebraic_algHom_iff D.val D.val.injective).mp hx
  let : (Rank.ring D).valuation.IsTrivialOn M := ⟨Rank.valuation_base D hf⟩
  change Rank.Hull M (D.val b)
  rw [← Rank.valuation_le_one]
  by_contra! hv
  have hb : b ≠ 0 := by rintro e; rw [e] at hv; simp at hv
  exact Valuation.transcendental_of_ne_one (v := (Rank.ring D).valuation) M b hb hv.ne' ha

variable [L.Structure M] [L.Structure K] (a : Agrees M) (dm : DC M) (b : Agrees K)
    (dk : DC K) [Algebra M K] (hf : StrictMono (algebraMap M K))

include a dm b dk hf in
theorem algebraic_range_poly (p : M[X]) (hp : p ≠ 0) (x : K)
    (hx : aeval x p = 0) : ∃ c : M, algebraMap M K c = x := by
  let : TopologicalSpace M := Preorder.topology M
  let : OrderTopology M := ⟨rfl⟩
  let : TopologicalSpace K := Preorder.topology K
  let : OrderTopology K := ⟨rfl⟩
  induction p using (measure (fun q : M[X] => q.natDegree)).wf.induction generalizing x with
  | h p ih =>
    let f := algebraMap M K
    by_cases hr : ∃ c, p.eval c = 0
    · obtain ⟨c,hc⟩ := hr
      obtain ⟨q,hq⟩ := dvd_iff_isRoot.mpr (show p.IsRoot c from hc)
      have hne : q ≠ 0 := fun e => hp (by rw [hq,e,mul_zero])
      have hlt : q.natDegree < p.natDegree := by
        rw [hq,(monic_X_sub_C c).natDegree_mul' hne,natDegree_X_sub_C]
        omega
      rw [hq,map_mul,map_sub,aeval_X,aeval_C,mul_eq_zero,sub_eq_zero] at hx
      exact hx.elim (fun h => ⟨c,h.symm⟩) (ih q hlt hne x)
    push Not at hr
    have hdeg : p.natDegree ≠ 0 := by
      intro he
      have heq := eq_C_of_natDegree_eq_zero he
      apply hp
      rw [heq,aeval_C] at hx
      have : p.coeff 0 = 0 := (algebraMap M K).injective (hx.trans (map_zero _).symm)
      rw [heq,this,map_zero]
    let q := C (p.eval 0) * p
    have hq (t) : 0 < q.eval t := by
      apply polynomial_positive a dm
      · simpa [q] using mul_self_pos.mpr (hr 0)
      · intro z
        simpa [q] using And.intro (hr 0) (hr z)
    have pos (c) : 0 < (q.map f).eval (f c) := by
      rw [eval_map_apply]
      simpa [f] using hf (hq c)
    obtain ⟨u,hu⟩ := algebraic_hull hf (x := x) ⟨p,hp,hx⟩
    have hu' : x ∈ Set.Icc (f (-u)) (f u) := by
      rw [map_neg]
      exact abs_le.mp hu
    have hqx : (q.map f).eval x = 0 := by
      rw [eval_map]
      change aeval x q = 0
      simp only [q,map_mul,hx,mul_zero]
    obtain ⟨z,hz,hder⟩ := polynomial_critical b dk _ (pos (-u)) (pos u) hu' hqx
    have hdz : aeval z p.derivative = 0 := by
      rw [derivative_map,show q = C (p.eval 0) * p from rfl,derivative_mul,
        derivative_C,zero_mul,zero_add,eval_map,eval₂_mul,eval₂_C] at hder
      exact (mul_eq_zero.mp hder).resolve_left ((map_ne_zero f).mpr (hr 0))
    obtain ⟨c,hc⟩ := ih p.derivative (natDegree_derivative_lt hdeg)
      (derivative_ne_zero.mpr hdeg) z hdz
    exact ((pos c).not_ge (by rwa [show f c = z from hc])).elim

include a dm b dk hf in
theorem algebraic_range {x : K} (hx : IsAlgebraic M x) :
    ∃ c : M, algebraMap M K c = x := by
  obtain ⟨p,hp,he⟩ := hx
  exact algebraic_range_poly a dm b dk hf p hp x he

end TarskiDC.Reg
#print axioms TarskiDC.Reg.algebraic_range
