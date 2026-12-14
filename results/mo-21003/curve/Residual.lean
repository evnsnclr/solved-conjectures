import JetData
import SectionRank
import Diagonal
import ResidualLift
import CurveCases

/-!
# A second point on the genus-one generic fibre

We take a section of the polar divisor of a function in K and impose
vanishing to all but one of its available orders at the diagonal.
The remaining one-dimensional ideal gives a point distinct from the
diagonal. See Residual.md for the argument.
-/

open FunctionField.Chart
open scoped TensorProduct Polynomial RatFunc
namespace MO21003
open PoleFiltration

theorem genus_one_embedding (k K : Type) [Field k] [Field K] [Algebra k K]
    [CharZero k] [CharZero K] [Algebra k[X] K] [Algebra (RatFunc k) K]
    [IsScalarTower k k[X] K] [IsScalarTower k[X] (RatFunc k) K]
    [FunctionField k K] [Algebra.IsSeparable (RatFunc k) K]
    [FunctionField.IsFullConstantField k K] (ht : Algebra.trdeg k K = 1)
    (hg : genus k K = 1) (hd : ∀ D : DivisorA k K, deg k K D ≠ 2) :
    ∃ σ : K →ₐ[k] K, σ ≠ AlgHom.id k K := by
  have hc (y : K) (hy : IsAlgebraic k y) : y ∈ Set.range (algebraMap k K) := by
    obtain ⟨c,hc⟩ := FunctionField.IsFullConstantField.algebraic_mem y hy
    exact ⟨c,hc.symm⟩
  have htr : Algebra.Transcendental k K := trdeg_ne_zero_iff.mp (ht.symm ▸ one_ne_zero)
  obtain ⟨x,hx⟩ := htr.transcendental
  obtain ⟨D,hD,hker,halg⟩ := field_parameter k K ht hc x hx
  have h3 := polar_degree_large k K hx hd
  have hp : 0 < deg k K (polarDivisor k K x) := by omega
  let s := (deg k K (polarDivisor k K x)).toNat - 1
  have hs : 0 < s := by unfold s; omega
  have hsd : (deg k K (polarDivisor k K x)).toNat = s + 1 := by unfold s; omega
  obtain ⟨ι,fint,z,i,j,hi,hj⟩ := basis_with_parameter k K x hx
  have hcard : Fintype.card ι = s + 1 := by
    rw [← Module.finrank_eq_card_basis z,finrank_V k K hg hp one_pos,one_mul,hsd]
  have hz : LinearIndependent k (fun i => (z i).val) :=
    z.linearIndependent.map' (V k K x 1).subtype
      (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  obtain ⟨a,ha,hrow,hlast⟩ := wronskian_solution D hker hz hcard
    (s.factorial : K) (by exact_mod_cast s.factorial_ne_zero)
  have hdim := (section_dimension k K hg hp ha z i j hi hj).trans hsd
  let R := poleRing k K x
  let u : R := intoRing k K x 1 (parameter k K x)
  let w (t : ι) : R := intoRing k K x 1 (z t)
  obtain ⟨θ,he,hne⟩ := residual_point D R u hD halg a w hs hrow hlast hdim
  have : IsFractionRing R K := isFractionRing k K hg hp
  have hi' : w i = 1 := Subtype.ext hi
  exact residual_embedding R ht ha hc hi' θ he hne

theorem genus_one_alternate {f : Binary} (hf : ∀ c : ℚ, f ≠ MvPolynomial.C c)
    [Algebra (Polynomial (base f)) K2] [Algebra (RatFunc (base f)) K2]
    [IsScalarTower (base f) (Polynomial (base f)) K2]
    [IsScalarTower (Polynomial (base f)) (RatFunc (base f)) K2]
    [FunctionField (base f) K2] [Algebra.IsSeparable (RatFunc (base f)) K2]
    [FunctionField.IsFullConstantField (base f) K2]
    (hg : genus (base f) K2 = 1)
    (hd : ∀ D : DivisorA (base f) K2, deg (base f) K2 D ≠ 2) :
    AlternatePoint f := by
  obtain ⟨σ,hn⟩ := genus_one_embedding (base f) K2 (pencil_trdeg hf) hg hd
  exact alternate_of_embedding σ hn

end MO21003
#print axioms MO21003.genus_one_embedding
#print axioms MO21003.genus_one_alternate
