import Mathlib

/-!
The induction on valuation levels uses two finite-rank additive groups.
The first indexes infinitesimal inputs. Every element of the group has a
Taylor witness, which need not be chosen homomorphically. The second indexes
field elements whose values distinguish all group elements. Passing to a
coarser valuation gives two ordinary integer-linear kernel/range splittings.
-/
noncomputable section
namespace TarskiDC.Level
open Cardinal Module
variable {K M Γ ι A T : Type} [Field K] [Field M] [Algebra M K]
    [LinearOrderedCommGroupWithZero Γ] [Fintype ι]
    [AddCommGroup A] [AddCommGroup T]

def Taylor (v : Valuation K Γ) (x y : K) : Prop :=
  v y = 1 ∧ ∀ n : ℕ,
    v (y - ∑ k ∈ Finset.range (n+1), x ^ k / (k.factorial : K)) ≤ v x ^ (n+1)

structure Inputs (v : Valuation K Γ) (A : Type) [AddCommGroup A] where
  x : A →ₗ[ℤ] K
  inj : Function.Injective x
  small : ∀ a, v (x a) < 1
  exp : ∀ a, ∃ y, Taylor v (x a) y

structure Values (v : Valuation K Γ) (T : Type) [AddCommGroup T] where
  t : AddChar T K
  sep : ∀ a, v (t a) = 1 → a = 0

def Base (M : Type) [Field M] [Algebra M K] (v : Valuation K Γ) : Prop :=
  ∀ x : M, x ≠ 0 → v (algebraMap M K x) = 1

def Coeff (M : Type) [Field M] [Algebra M K] (v : Valuation K Γ) : Prop :=
  Base M v ∧ ∀ z, v z ≤ 1 → ∃ c : M, v (z - algebraMap M K c) < 1

def TopLevel (v : Valuation K Γ) : Prop :=
  ∀ z w : K, 1 < v z → ∃ n : ℕ, v w < v z ^ n

def RankOneBound : Prop :=
  ∀ {ι τ C K Γ : Type} [Fintype ι] [Fintype τ] [Field K] [CharZero K]
    [Field C] [CharZero C] [Algebra C K] [LinearOrderedCommGroupWithZero Γ]
    [IsAlgClosed K] (v : Valuation K Γ), Function.Surjective v →
    Coeff C v → TopLevel v → ∀ (x y : ι → K) (t : τ → K),
    (∀ i, v (x i) < 1) → (∀ i, Taylor v (x i) (y i)) →
    (∀ m : ι → ℤ, (∑ i, m i • x i) = 0 → m = 0) →
    (∀ i, t i ≠ 0) → (∀ m : τ → ℤ, (∏ j, v (t j) ^ m j) = 1 → m = 0) →
    (↑(Fintype.card ι + Fintype.card τ) : Cardinal) ≤ Algebra.trdeg C K

theorem char_ne_zero (t : AddChar T K) (a : T) : t a ≠ 0 := by
  intro h
  have hc := t.map_add_eq_mul a (-a)
  simp [h] at hc

def valueMap (v : Valuation K Γ) (t : AddChar T K) : T →ₗ[ℤ] Additive Γˣ :=
  AddMonoidHom.toIntLinearMap {
    toFun := fun i => Additive.ofMul (Units.mk0 (v (t i)) (by
      rw [v.ne_zero_iff]; exact char_ne_zero _ _))
    map_zero' := by
      apply Additive.toMul.injective
      apply Units.ext
      change v (t 0) = 1
      simp
    map_add' := by
      intro a b
      apply Additive.toMul.injective
      apply Units.ext
      change v (t (a + b)) = v (t a) * v (t b)
      rw [t.map_add_eq_mul,map_mul] }

@[simp] theorem valueMap_eq_zero (v : Valuation K Γ) (t : AddChar T K) (a : T) :
    valueMap v t a = 0 ↔ v (t a) = 1 := by
  constructor
  · intro h
    exact congrArg (fun w : Additive Γˣ => (w.toMul : Γ)) h
  · intro h
    apply Additive.toMul.injective
    apply Units.ext
    exact h

theorem char_sum (t : AddChar T K) (z : ι → T) (m : ι → ℤ) :
    t (∑ i, m i • z i) = ∏ i, t (z i) ^ m i := by
  classical
  suffices ∀ s : Finset ι, t (∑ i ∈ s, m i • z i) = ∏ i ∈ s, t (z i) ^ m i from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.prod_insert hi,t.map_add_eq_mul,t.map_zsmul_eq_zpow,ih]

theorem independent_coeff {z : ι → A} (hz : LinearIndependent ℤ z)
    (m : ι → ℤ) (h : ∑ i, m i • z i = 0) : m = 0 :=
  funext (Fintype.linearIndependent_iff.mp hz m h)

theorem rank_top [CharZero K] [IsAlgClosed K] [CharZero M] (hb : RankOneBound)
    {v : Valuation K Γ} (hs : Function.Surjective v)
    (hc : Coeff M v) (ht : TopLevel v) (u : Inputs v A) (t : AddChar T K)
    [Module.Finite ℤ A] [Module.Finite ℤ T] :
    Module.rank ℤ A + Module.rank ℤ (LinearMap.range (valueMap v t)) ≤
      Algebra.trdeg M K := by
  classical
  obtain ⟨s,hsr,hsi⟩ := exists_set_linearIndependent ℤ A
  obtain ⟨q,hqr,hqi⟩ := exists_set_linearIndependent ℤ (LinearMap.range (valueMap v t))
  let : Fintype s := @Fintype.ofFinite s
    (by exact hsi.finite)
  let : Fintype q := @Fintype.ofFinite q
    (by exact hqi.finite)
  choose y hy using fun i : s => u.exp i
  have images (j : q) : ∃ z, valueMap v t z = j.val.val := j.val.property
  choose z hz using images
  rw [← hsr,← hqr, Cardinal.mk_fintype,Cardinal.mk_fintype,← Nat.cast_add]
  apply hb v hs hc ht (fun i : s => u.x i) y (fun j => t (z j)) (fun i => u.small i) hy
  · intro m hm
    apply independent_coeff hsi m
    apply u.inj
    rw [map_sum, map_zero]; simp only [map_zsmul]; exact hm
  · exact fun j => char_ne_zero t (z j)
  · intro m hm
    apply independent_coeff hqi m
    apply Subtype.ext
    change (↑(∑ j : q, m j • (j.val : LinearMap.range (valueMap v t))) : Additive Γˣ) = 0
    have h := (valueMap_eq_zero v t (∑ j : q, m j • z j)).mpr (by
      rw [char_sum,map_prod]
      simpa only [map_zpow₀] using hm)
    simp only [map_sum,map_zsmul,hz] at h
    simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower] using h

end TarskiDC.Level
#print axioms TarskiDC.Level.rank_top
