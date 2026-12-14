import Rigidity
import Mathlib.FieldTheory.Galois.Basic

/-!
# Galois descent of a second point in genus one

Let K = ℚ(X,Y), k = ℚ(f) and let the generic fibre have a smooth projective
model of genus one. Choose an origin after a finite Galois extension k'/k,
and take L = Kk'. The L-points form an abelian group using this origin.
The Galois action is affine, and the generic point P is fixed.

Use three times the orbit divisor of the origin, of degree d = 3 |Gal(L/K)|.
The residual point in the class of that divisor minus (d-1)P is fixed.
Its coordinates descend to K. Working modulo the subgroup of constant points
proves both that the residual point lies in the affine chart and that it
differs from P.

The formalization starts from the group, action, and chart data below.
Obtaining those data from a genus-one curve remains a geometric step.
-/

noncomputable section
namespace MO21003

/-- The orbit argument only needs an affine group action and a subgroup of
constants. The origin can move under the action. -/
theorem orbit_residual {G A : Type*} [Group G] [Finite G] [AddCommGroup A]
    [MulAction G A] (P : A) (C : AddSubgroup A)
    (linear : G → A →+ A)
    (affine : ∀ (σ : G) (x y : A), σ • x - σ • y = linear σ (x - y))
    (fixed : ∀ σ : G, σ • P = P)
    (orbit : ∀ σ : G, σ • (0 : A) ∈ C)
    (generic : ∀ n : ℕ, 0 < n → n • P ∉ C) :
    ∃ Q : A, Q ∉ C ∧ Q ≠ P ∧ ∀ σ : G, σ • Q = Q := by
  classical
  let := Fintype.ofFinite G
  let n := Fintype.card G
  have hn : 0 < n := Fintype.card_pos
  let D := ∑ τ : G, (τ • (0 : A) - P)
  have hD (σ : G) : linear σ D = D := by
    calc
      _ = ∑ τ : G, ((σ * τ) • (0 : A) - P) := by
        unfold D
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro τ _
        rw [← affine, fixed, mul_smul]
      _ = D := Equiv.sum_comp (Equiv.mulLeft σ) (fun τ => τ • (0 : A) - P)
  have hS : D + n • P ∈ C := by
    have h : D + n • P = ∑ τ : G, τ • (0 : A) := by
      simp [D, n, Finset.sum_sub_distrib]
    rw [h]
    exact C.sum_mem fun τ _ => orbit τ
  let Q := (3 : ℕ) • D + P
  have hd : 1 + (3 * n - 1) = 3 * n := by omega
  have hP : P + (3 * n - 1) • P = (3 * n) • P := by
    calc
      _ = (1 + (3 * n - 1)) • P := by rw [add_smul, one_smul]
      _ = (3 * n) • P := by rw [hd]
  have hres : Q + (3 * n - 1) • P ∈ C := by
    have h : Q + (3 * n - 1) • P = (3 : ℕ) • (D + n • P) := by
      unfold Q
      rw [add_assoc, hP, smul_add, ← mul_smul]
    rw [h]
    exact C.nsmul_mem hS 3
  refine ⟨Q, ?_, ?_, ?_⟩
  · intro h
    apply generic (3 * n - 1) (by omega)
    simpa only [add_sub_cancel_left] using C.sub_mem hres h
  · intro h
    rw [h, hP] at hres
    exact generic (3 * n) (by omega) hres
  · intro σ
    apply sub_left_injective (b := P)
    calc
      σ • Q - P = σ • Q - σ • P := by rw [fixed]
      _ = linear σ (Q - P) := affine σ Q P
      _ = Q - P := by rw [show Q = (3 : ℕ) • D + P from rfl, add_sub_cancel_right,
        map_nsmul, hD]

open MvPolynomial

/-- Data on the completed fibre after choosing an origin over a finite
extension of k. The group A represents the L-points. Constants contain the
boundary and all conjugates of the origin. On nonconstant points, `xy` is
the equivariant coordinate chart of the original affine fibre. Its values
on constants play no role. -/
structure GenusOneChart (f : Binary) (L : Type*) [Field L] [Algebra PlaneField L]
    [Algebra ℚ L] (A : Type*) [AddCommGroup A] [MulAction (L ≃ₐ[PlaneField] L) A] where
  P : A
  constants : AddSubgroup A
  linear : (L ≃ₐ[PlaneField] L) → A →+ A
  affine : ∀ (σ : L ≃ₐ[PlaneField] L) (x y : A), σ • x - σ • y = linear σ (x - y)
  fixed : ∀ σ : L ≃ₐ[PlaneField] L, σ • P = P
  orbit : ∀ σ : L ≃ₐ[PlaneField] L, σ • (0 : A) ∈ constants
  generic : ∀ n : ℕ, 0 < n → n • P ∉ constants
  xy : A → L × L
  coordinates : xy P = (algebraMap PlaneField L (algebraMap Binary PlaneField (X 0)),
    algebraMap PlaneField L (algebraMap Binary PlaneField (X 1)))
  injective : Set.InjOn xy {x | x ∉ constants}
  equivariant : ∀ (σ : L ≃ₐ[PlaneField] L) (x : A), x ∉ constants → σ • x ∉ constants →
    xy (σ • x) = (σ (xy x).1, σ (xy x).2)
  equation : ∀ x : A, x ∉ constants →
    MvPolynomial.aeval ![(xy x).1, (xy x).2] f =
      algebraMap PlaneField L (algebraMap Binary PlaneField f)

/-- The conclusion unfolds to `AlternatePoint f`. No injectivity or
surjectivity of the polynomial is used to construct this pair. -/
theorem GenusOneChart.alternate_point {f : Binary} {L A : Type*} [Field L]
    [Algebra PlaneField L] [Algebra ℚ L] [FiniteDimensional PlaneField L]
    [IsGalois PlaneField L] [AddCommGroup A] [MulAction (L ≃ₐ[PlaneField] L) A]
    (H : GenusOneChart f L A) :
    ∃ r s : PlaneField, MvPolynomial.aeval ![r,s] f = algebraMap Binary PlaneField f ∧
      (r,s) ≠ (algebraMap Binary PlaneField (X 0), algebraMap Binary PlaneField (X 1)) := by
  obtain ⟨Q,hQ,hne,hfix⟩ :=
    orbit_residual H.P H.constants H.linear H.affine H.fixed H.orbit H.generic
  have he (σ : L ≃ₐ[PlaneField] L) :
      σ (H.xy Q).1 = (H.xy Q).1 ∧ σ (H.xy Q).2 = (H.xy Q).2 := by
    have h := H.equivariant σ Q hQ (by rw [hfix]; exact hQ)
    rw [hfix] at h
    exact Prod.mk.inj h.symm
  obtain ⟨r, hr⟩ := (IsGalois.mem_range_algebraMap_iff_fixed _).mpr (fun σ => (he σ).1)
  obtain ⟨s, hs⟩ := (IsGalois.mem_range_algebraMap_iff_fixed _).mpr (fun σ => (he σ).2)
  refine ⟨r,s,?_,?_⟩
  · let ι := algebraMap PlaneField L
    apply ι.injective
    have hc : ι.comp (algebraMap ℚ PlaneField) = algebraMap ℚ L := Subsingleton.elim _ _
    have hx : (fun i : Fin 2 => ι (![r,s] i)) = ![(H.xy Q).1,(H.xy Q).2] := by
      funext i
      fin_cases i
      · exact hr
      · exact hs
    rw [MvPolynomial.map_aeval, hc, hx]
    exact H.equation Q hQ
  · intro h
    apply hne
    have hP : H.P ∉ H.constants := by simpa only [one_smul] using H.generic 1 one_pos
    apply H.injective hQ hP
    obtain ⟨h₀,h₁⟩ := Prod.mk.inj h
    rw [H.coordinates, ← h₀, ← h₁, hr, hs]

/-- A genus-one presentation over some finite Galois extension of the plane
field. All data are on the generic fibre. -/
def HasGenusOneChart (f : Binary) : Prop :=
  ∃ (L : Type) (_ : Field L) (_ : Algebra PlaneField L) (_ : Algebra ℚ L)
    (_ : FiniteDimensional PlaneField L) (_ : IsGalois PlaneField L)
    (A : Type) (_ : AddCommGroup A) (_ : MulAction (L ≃ₐ[PlaneField] L) A),
    Nonempty (GenusOneChart f L A)

theorem HasGenusOneChart.alternate_point {f : Binary} (h : HasGenusOneChart f) :
    ∃ r s : PlaneField, MvPolynomial.aeval ![r,s] f = algebraMap Binary PlaneField f ∧
      (r,s) ≠ (algebraMap Binary PlaneField (X 0), algebraMap Binary PlaneField (X 1)) := by
  obtain ⟨L,hL,hK,hℚ,hfd,hgal,A,hA,hG,⟨H⟩⟩ := h
  exact H.alternate_point

theorem no_genus_one_chart {f : Binary} (hi : Function.Injective (atPair f)) :
    ¬ HasGenusOneChart f := by
  intro h
  obtain ⟨_,_,he,hne⟩ := h.alternate_point
  exact hne (generic_rigidity hi he)

end MO21003
#print axioms MO21003.HasGenusOneChart.alternate_point
#print axioms MO21003.no_genus_one_chart
