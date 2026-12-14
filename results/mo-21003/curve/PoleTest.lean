import TaylorOrder
import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Data.Rat.Cast.CharZero

/-! # Sufficient valuation inequalities for a rational form in the plane

For s = x + c y, the coefficient z of dx ∧ dy may be tested in either
of two ways. A strict order estimate on s y z suffices. Otherwise one
may express z by a proper rational function in y over ℚ[s] and bound
its simple-pole residues in a valued splitting field.
-/
open Polynomial
namespace MO21003
open TaylorOrder
noncomputable section

variable {K Γ : Type} [Field K] [Algebra ℚ K] [LinearOrderedCommGroupWithZero Γ]

def SplitAtOver (A : Type) [CommRing A] [Algebra A K] (V : Valuation K Γ) (s y z : K) : Prop :=
  ∃ (L Λ : Type) (_ : Field L) (_ : Algebra K L) (_ : Algebra A L)
    (_ : IsScalarTower A K L) (_ : LinearOrderedCommGroupWithZero Λ) (v : Valuation L Λ),
    (∀ x y, v (algebraMap K L x) ≤ v (algebraMap K L y) ↔ V x ≤ V y) ∧
    ∃ (p q : Polynomial A) (I : Finset ℕ) (r : ℕ → L),
      p.map (algebraMap A L) = Lagrange.nodal I r ∧ Set.InjOn r I ∧
      (q.map (algebraMap A L)).degree < (p.map (algebraMap A L)).degree ∧
      aeval y p ≠ 0 ∧ z = aeval y q / aeval y p ∧
      ∀ i ∈ I, v (algebraMap K L s * (aeval (r i) q / aeval (r i) p.derivative)) < 1

def SplitAt (V : Valuation K Γ) (s y z : K) : Prop :=
  SplitAtOver (Algebra.adjoin ℚ ({s} : Set K)) V s y z

def PoleTest (V : Valuation K Γ) (x y z : K) : Prop :=
  ∃ c : ℚ, let s := x + algebraMap ℚ K c * y
           s ≠ 0 ∧ (V (s*y*z) < 1 ∨ SplitAt V s y z)

private theorem kill_adjoin (s : K) (D : Derivation ℚ K K) (hs : D s = 0)
    (a : Algebra.adjoin ℚ ({s} : Set K)) :
    D (algebraMap (Algebra.adjoin ℚ ({s} : Set K)) K a) = 0 := by
  change D (a : K) = 0
  refine Algebra.adjoin_induction (p := fun x _ => D x = 0) ?_ D.map_algebraMap ?_ ?_ a.2
  · rintro x (rfl : x = s)
    exact hs
  · intro x y _ _ hx hy
    rw [map_add,hx,hy,add_zero]
  · intro x y _ _ hx hy
    rw [D.leibniz,hx,hy,smul_zero,smul_zero,add_zero]

theorem PoleTest.bound {V : Valuation K Γ} {x y z : K} (h : PoleTest V x y z)
    (hnat : ∀ n : ℕ, n ≠ 0 → V (n : K) = 1)
    {π : K} (hπ : Uniformizer V π)
    (J : K → Derivation ℚ K K) (hswap : ∀ x y, J x y = -J y x)
    (hself : ∀ x, J x x = 0)
    (hloc : ∀ x y, V x ≤ 1 → V y ≤ 1 → V (J x y) ≤ 1) :
    V (J x y * z) ≤ 1 := by
  obtain ⟨c,hs,hc⟩ := h
  let s := x + algebraMap ℚ K c * y
  change s ≠ 0 at hs
  have he : J x y = J s y := by
    rw [hswap x y, hswap s y]
    unfold s
    rw [map_add,(J y).leibniz,hself,(J y).map_algebraMap,smul_zero,smul_zero,add_zero,add_zero]
  rw [he]
  rcases hc with hsmall | hsplit
  · have hD := normalized_bound V hπ hnat J hswap hself hloc s hs y
    apply hπ.cancel
    calc
      _ = V (s * (z * (((π/s) • J s) y))) := by
        rw [Derivation.smul_apply, smul_eq_mul]
        congr 1
        field_simp
      _ ≤ V (s*y*z) := by
        rw [mul_right_comm s y z, mul_assoc s z y, map_mul, map_mul, map_mul, map_mul]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hD zero_le) zero_le
      _ < 1 := hsmall
  · change SplitAt V s y z at hsplit
    obtain ⟨L,Λ,hL,ht,ha,hst,hΛ,v,hv,p,q,I,r,hp,hr,hq,hw,rfl,hb⟩ := hsplit
    exact @jacobian_le _ K L Γ _ _ hL _ _ ht ha hst ℕ I r ℚ Λ _ _ hΛ
      V v hv hnat π hπ J hswap hself hloc p q hp hr hq y s hw hs
      (kill_adjoin s (J s) (hself s)) hb

end
end MO21003
#print axioms MO21003.PoleTest.bound
