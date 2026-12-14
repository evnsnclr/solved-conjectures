import AdjointNodes
import GenericExtension

/-!
# From a cleared generic adjoint to split residues over an arbitrary valued field
-/

open Polynomial
namespace MO21003

variable {F K Γ : Type} [Field F] [Field K] [Algebra F K]
    [LinearOrderedCommGroupWithZero Γ]

/-- The generic trace calculation should provide this after clearing denominators.
The variable order in Q is x, y, parameter, with parameter outermost. -/
def GenericAdjoint (p : F[X][X]) (Q : F[X][X][X]) : Prop :=
  ∀ (L Δ : Type) [Field L] [IsAlgClosed L] [Algebra F L]
    [LinearOrderedCommGroupWithZero Δ] (v : Valuation L Δ) (x u : L),
    1 < v x → GenericResidue v F u →
    let P := (Q.map (mapRingHom (aeval x).toRingHom)).eval (C u)
    P.degree < p.natDegree ∧ StrictAdjoint v x P (member p x - C u)

theorem member_map {L : Type} [Field L] [Algebra F L] [Algebra K L] [IsScalarTower F K L]
    (q : F[X][X]) (x : K) :
    (member q x).map (algebraMap K L) = member q (algebraMap K L x) := by
  unfold member
  rw [map_map]
  congr 1
  ext <;> simp [IsScalarTower.algebraMap_apply F K L]

/-- The denominator and numerator are represented over A, for example A=F[x].
This conclusion gives the extension, nodes and residue bounds of SplitAtOver. -/
theorem GenericAdjoint.specialize [CharZero F] {p : F[X][X]} (hm : p.Monic)
    (hd : p.natDegree ≠ 0) {Q : F[X][X][X]} (h : GenericAdjoint p Q)
    (V : Valuation K Γ) (hF : ∀ a : F, V (algebraMap F K a) ≤ 1)
    {x : K} (hx : 1 < V x) {a : F} (ha : (infinityCertificate p).eval a ≠ 0)
    (n : ℕ) (hdegree : (Q.coeff n).degree < p.natDegree)
    {A : Type} [CommRing A] [Algebra A K] (f g : A[X])
    (hf : f.map (algebraMap A K) = member p x - C (algebraMap F K a))
    (hg : g.map (algebraMap A K) = member (Q.coeff n) x) :
    ∃ (L Δ : Type) (_ : Field L) (_ : Algebra K L) (_ : Algebra A L)
      (_ : IsScalarTower A K L) (_ : LinearOrderedCommGroupWithZero Δ)
      (v : Valuation L Δ),
      (∀ b c, v (algebraMap K L b) ≤ v (algebraMap K L c) ↔ V b ≤ V c) ∧
      ∃ (I : Finset ℕ) (r : ℕ → L),
        f.map (algebraMap A L) = Lagrange.nodal I r ∧ Set.InjOn r I ∧
        (g.map (algebraMap A L)).degree < (f.map (algebraMap A L)).degree ∧
        ∀ i ∈ I, v (algebraMap K L x * (aeval (r i) g / aeval (r i) f.derivative)) < 1 := by
  obtain ⟨L, Δ, _, _, _, _, _, _, v, u, hv, hu⟩ := exists_generic_valued_extension F V hF
  let _ : Algebra A L := ((algebraMap K L).comp (algebraMap A K)).toAlgebra
  have : IsScalarTower A K L := IsScalarTower.of_algebraMap_eq' rfl
  let y := algebraMap K L x
  have hy : 1 < v y := by
    simpa [y] using (hv x 1).not.mpr (by simpa using hx)
  have ht := StrictAdjoint.affine_coeff_constant v hm hd hy hu
    (Q := Q.map (mapRingHom (aeval y).toRingHom)) (fun z => h L Δ v y z hy) ha n
  rw [coeff_map] at ht
  have hf' : f.map (algebraMap A L) = member p y - C (algebraMap F L a) := by
    rw [IsScalarTower.algebraMap_eq A K L, ← map_map, hf, Polynomial.map_sub, Polynomial.map_C,
      member_map, ← IsScalarTower.algebraMap_apply F K L]
  have hg' : g.map (algebraMap A L) = member (Q.coeff n) y := by
    rw [IsScalarTower.algebraMap_eq A K L, ← map_map, hg, member_map]
  have ht' : StrictAdjoint v y (g.map (algebraMap A L)) (f.map (algebraMap A L)) := by
    rw [hf', hg']
    exact ht
  have hm' : (f.map (algebraMap A L)).Monic := by
    rw [hf']
    simpa [pencilAt] using pencilAt_monic hm hd 0 y (algebraMap F L a)
  obtain ⟨I, r, hnod, hr, hb⟩ := ht'.nodes_aeval v hm'
  refine ⟨L, Δ, inferInstance, inferInstance, inferInstance, this, inferInstance, v, hv, I, r, hnod, hr, ?_, hb⟩
  rw [hf', hg']
  have hpd : (member p y - C (algebraMap F L a)).degree = p.natDegree := by
    simpa [pencilAt] using pencilAt_degree hm hd 0 y (algebraMap F L a)
  rw [hpd]
  exact degree_map_le.trans_lt hdegree

#print axioms GenericAdjoint.specialize
end MO21003
