import RiemannRoch.RiemannRochTheorem.Basic
import RiemannRoch.Genus.Polar
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.RingTheory.Flat.Basic
import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.LinearAlgebra.Dimension.Constructions
import GradedUnit

/-!
# Pole filtration of a genus-one function field

We work directly with Guanghao Li's chart, divisor, and Riemann–Roch APIs
at dbca5beed1da77e2ecd1eec207d0451fa57e8aa6. For a fixed function x with
positive polar degree d, the spaces V n = L(n (x)∞) have dimension n d in
positive degree. Their union is a subalgebra with fraction field K.

Over K, let F be a sum of simple tensors aᵢ ⊗ zᵢ, with coefficients
independent over k and zᵢ in V 1 including x. We show that multiplication
by F raises the filtration by one and reflects membership in each step.
The proof uses the commutative algebra of normalized operators on the
graded pieces and the invertibility test in GradedUnit.
-/

open scoped Polynomial RatFunc WithZero
open FunctionField FunctionField.Chart
noncomputable section

namespace MO21003.PoleFiltration

variable (k K : Type*) [Field k] [Field K]
    [Algebra k K] [Algebra k[X] K] [Algebra k⟮X⟯ K]
    [IsScalarTower k k[X] K] [IsScalarTower k[X] k⟮X⟯ K]
    [_root_.FunctionField k K] [Algebra.IsSeparable k⟮X⟯ K]

abbrev V (x : K) (n : ℕ) : Submodule k K :=
  RRspace k K (n • polarDivisor k K x)

theorem mono (x : K) {m n : ℕ} (h : m ≤ n) : V k K x m ≤ V k K x n :=
  RRspace_mono k K (nsmul_le_nsmul_polar k K (polarDivisor_nonneg k K x) h)

theorem mul_mem {x a b : K} {m n : ℕ} (ha : a ∈ V k K x m) (hb : b ∈ V k K x n) :
    a * b ∈ V k K x (m + n) := by
  unfold V
  rw [add_smul]
  exact memRRspace.mul_mem k K ha hb

theorem self_mem (x : K) : x ∈ V k K x 1 := by
  unfold V
  rw [one_smul]
  by_cases hx : x = 0
  · rw [hx]
    exact Submodule.zero_mem _
  exact memRRspace_polarDivisor_of_ne_zero k K hx

/-- Multiplication by x induces an injection on every positive graded piece. -/
theorem mul_cancel {x y : K} {n : ℕ} (hy : y ∈ V k K x (n+1))
    (hxy : x * y ∈ V k K x (n+1)) : y ∈ V k K x n := by
  by_cases hx : x = 0
  · simpa only [V, hx, polarDivisor_zero, smul_zero] using hy
  intro v
  let d := polarDivisor k K x v
  change placeValuation k K v y ≤ WithZero.exp ((n : ℤ) * d)
  by_cases hd : d = 0
  · have h : placeValuation k K v y ≤ WithZero.exp (((n+1 : ℕ) : ℤ) * d) := hy v
    simpa only [hd, mul_zero] using h
  have hv : placeValuation k K v x = WithZero.exp d := by
    have h := placeValuation_eq_exp_neg_principalDivisor k K
      (Additive.ofMul (Units.mk0 x hx)) v
    let a := -(principalDivisorA k K (Additive.ofMul (Units.mk0 x hx)) v)
    change placeValuation k K v x = WithZero.exp a at h
    have he : d = max a 0 := by
      unfold d polarDivisor a
      rw [dite_eq_right hx, Finsupp.sup_apply, Finsupp.neg_apply, Finsupp.zero_apply]
    have ha : 0 ≤ a := le_of_not_ge fun h' => hd (he.trans (max_eq_right h'))
    rw [he, max_eq_left ha]
    exact h
  apply (mul_le_mul_iff_right₀ (WithZero.exp_pos : 0 < WithZero.exp d)).mp
  rw [← WithZero.exp_add, ← hv, ← map_mul]
  have he : d + (n : ℤ) * d = ((n+1 : ℕ) : ℤ) * d := by push_cast; ring
  rw [he]
  exact hxy v

/-- All functions with poles confined to the polar support of x. -/
def poleRing (x : K) : Subalgebra k K where
  carrier := { y | ∃ n : ℕ, y ∈ V k K x n }
  zero_mem' := ⟨0, Submodule.zero_mem _⟩
  one_mem' := ⟨0, by rw [V, zero_smul]; exact memRRspace.one_mem k K⟩
  add_mem' := by
    rintro y z ⟨m,hm⟩ ⟨n,hn⟩
    exact ⟨max m n, Submodule.add_mem _
      (mono k K x (le_max_left _ _) hm) (mono k K x (le_max_right _ _) hn)⟩
  mul_mem' := by
    rintro y z ⟨m,hm⟩ ⟨n,hn⟩
    exact ⟨m+n, mul_mem k K hm hn⟩
  algebraMap_mem' c := by
    refine ⟨0, ?_⟩
    rw [V, zero_smul]
    intro v
    simpa using placeValuation_algebraMap_le_one k K v c

/-- The chosen function viewed in the first filtered piece. -/
def parameter (x : K) : V k K x 1 := ⟨x, self_mem k K x⟩

/-- Inclusion of one step of the filtration in the full pole ring. -/
def intoRing (x : K) (n : ℕ) : V k K x n →ₗ[k] poleRing k K x where
  toFun y := ⟨y.val, n, y.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem intoRing_injective (x : K) (n : ℕ) : Function.Injective (intoRing k K x n) :=
  fun _ _ h => Subtype.ext (congrArg (fun y : poleRing k K x => y.val) h)

/-- The n-th lower subspace inside the next filtered piece. -/
abbrev lower (x : K) (n : ℕ) : Submodule k (V k K x (n+1)) :=
  (V k K x n).comap (V k K x (n+1)).subtype

/-- Indexing starts with G₁ = V₁/V₀ at n = 0. -/
abbrev Gr (x : K) (n : ℕ) := (V k K x (n+1)) ⧸ lower k K x n

def filteredMul {x : K} (n : ℕ) (z : V k K x 1) :
    V k K x n →ₗ[k] V k K x (n+1) where
  toFun y := ⟨y.val * z.val, mul_mem k K y.property z.property⟩
  map_add' y w := Subtype.ext (add_mul y.val w.val z.val)
  map_smul' a y := Subtype.ext (smul_mul_assoc a y.val z.val)

/-- Each z in V₁ gives a linear map from Gₙ₊₁ to Gₙ₊₂. -/
def gradedMul {x : K} (n : ℕ) (z : V k K x 1) :
    Gr k K x n →ₗ[k] Gr k K x (n+1) :=
  (lower k K x n).mapQ (lower k K x (n+1)) (filteredMul k K (n+1) z)
    (fun _ h => mul_mem k K (m := n) h z.property)

theorem gradedMul_mk {x : K} (n : ℕ) (z : V k K x 1) (y : V k K x (n+1)) :
    gradedMul k K n z (Submodule.Quotient.mk y) =
      Submodule.Quotient.mk (filteredMul k K (n+1) z y) := rfl

theorem gradedMul_comm {x : K} (n : ℕ) (z w : V k K x 1) (y : Gr k K x n) :
    gradedMul k K (n+1) z (gradedMul k K n w y) =
      gradedMul k K (n+1) w (gradedMul k K n z y) := by
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  rw [gradedMul_mk, gradedMul_mk, gradedMul_mk, gradedMul_mk]
  apply congrArg Submodule.Quotient.mk
  exact Subtype.ext (mul_right_comm a.val w.val z.val)

theorem parameter_injective (x : K) (n : ℕ) :
    Function.Injective (gradedMul k K n (parameter k K x)) := by
  rw [← LinearMap.ker_eq_bot]
  apply eq_bot_iff.mpr
  intro y hy
  rw [LinearMap.mem_ker] at hy
  change y = 0
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  rw [gradedMul_mk, Submodule.Quotient.mk_eq_zero] at hy
  rw [Submodule.Quotient.mk_eq_zero]
  change a.val * x ∈ V k K x (n+1) at hy
  rw [mul_comm] at hy
  exact mul_cancel k K a.property hy

variable [IsFullConstantField k K]

/-- Riemann–Roch in genus one on every divisor of positive degree. -/
theorem ell_pos_degree (hg : genus k K = 1) {D : DivisorA k K} (hD : 0 < deg k K D) :
    (ell k K D : ℤ) = deg k K D := by
  obtain ⟨W,hW⟩ := exists_isCanonical k K
  have h₀ := riemann_roch k K hW 0
  rw [ell_zero, deg_zero, sub_zero, hg] at h₀
  have h₁ := riemann_roch k K hW W
  rw [sub_self, ell_zero, hg] at h₁
  have hneg : deg k K (W - D) < 0 := by rw [deg_sub]; omega
  have h := riemann_roch k K hW D
  rw [hg, RRspace_neg_deg_ell k K hneg] at h
  omega

/-- For n positive the nth space has dimension n times the weighted polar degree. -/
theorem finrank_V (hg : genus k K = 1) {x : K}
    (hd : 0 < deg k K (polarDivisor k K x)) {n : ℕ} (hn : 0 < n) :
    Module.finrank k (V k K x n) = n * (deg k K (polarDivisor k K x)).toNat := by
  have h : 0 < deg k K (n • polarDivisor k K x) := by
    rw [deg_nsmul]
    exact mul_pos (by exact_mod_cast hn) hd
  have he := ell_pos_degree k K hg h
  rw [deg_nsmul] at he
  change ell k K (n • polarDivisor k K x) = _
  apply Int.ofNat_inj.mp
  rw [Nat.cast_mul, Int.toNat_of_nonneg hd.le, he]

/-- Clear the poles of any element with one nonzero function in V n. -/
theorem clear_poles (hg : genus k K = 1) {x : K}
    (hd : 0 < deg k K (polarDivisor k K x)) (y : K) :
    ∃ (n : ℕ) (w : K), w ≠ 0 ∧ w ∈ V k K x n ∧ y * w ∈ V k K x n := by
  let D := polarDivisor k K x
  let E := polarDivisor k K y
  let n := (deg k K E).toNat + 1
  have h : 0 < deg k K (n • D - E) := by
    rw [deg_sub, deg_nsmul]
    have hd' : 1 ≤ deg k K D := hd
    have h₀ := mul_le_mul_of_nonneg_left hd' (Int.natCast_nonneg n)
    rw [mul_one] at h₀
    unfold n at *
    omega
  have he := ell_pos_degree k K hg h
  have hpos : 0 < Module.finrank k (RRspace k K (n • D - E)) := by
    change 0 < ell k K (n • D - E)
    omega
  obtain ⟨w,hw⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hpos
  have hw₀ : (w : K) ≠ 0 := fun e => hw (Subtype.ext e)
  have hw₁ : (w : K) ∈ V k K x n :=
    RRspace_mono k K (sub_le_self _ (polarDivisor_nonneg k K y)) w.property
  have hy : memRRspace k K E y := by
    have hy' := self_mem k K y
    rw [V, one_smul] at hy'
    exact hy'
  have hw₂ := memRRspace.mul_mem k K hy w.property
  rw [add_sub_cancel] at hw₂
  exact ⟨n, w, hw₀, hw₁, hw₂⟩

theorem isFractionRing (hg : genus k K = 1) {x : K}
    (hd : 0 < deg k K (polarDivisor k K x)) : IsFractionRing (poleRing k K x) K := by
  apply IsFractionRing.of_field
  intro y
  obtain ⟨n,w,hw,hw₁,hw₂⟩ := clear_poles k K hg hd y
  refine ⟨⟨y*w, n, hw₂⟩, ⟨w, n, hw₁⟩, ?_⟩
  exact (mul_div_cancel_right₀ y hw).symm

/-- The dimension is constant from G₂ onward. -/
theorem finrank_Gr (hg : genus k K = 1) {x : K}
    (hd : 0 < deg k K (polarDivisor k K x)) {n : ℕ} (hn : 0 < n) :
    Module.finrank k (Gr k K x n) = (deg k K (polarDivisor k K x)).toNat := by
  have h := finrankRRspaceDiff_add_ell k K
    (nsmul_le_nsmul_polar k K (polarDivisor_nonneg k K x) (Nat.le_succ n))
  change Module.finrank k (Gr k K x n) + Module.finrank k (V k K x n) =
    Module.finrank k (V k K x (n+1)) at h
  rw [finrank_V k K hg hd hn, finrank_V k K hg hd (Nat.succ_pos n), Nat.succ_mul] at h
  omega

/-- On grades G₂ and higher the parameter gives an isomorphism. -/
def parameterEquiv (hg : genus k K = 1) {x : K}
    (hd : 0 < deg k K (polarDivisor k K x)) {n : ℕ} (hn : 0 < n) :
    Gr k K x n ≃ₗ[k] Gr k K x (n+1) :=
  (gradedMul k K n (parameter k K x)).linearEquivOfInjective
    (parameter_injective k K x n)
    ((finrank_Gr k K hg hd hn).trans (finrank_Gr k K hg hd (Nat.succ_pos n)).symm)

/-- Normalize multiplication by z by the inverse of multiplication by x. -/
def normalized (hg : genus k K = 1) {x : K}
    (hd : 0 < deg k K (polarDivisor k K x)) {n : ℕ} (hn : 0 < n)
    (z : V k K x 1) : Module.End k (Gr k K x n) :=
  (parameterEquiv k K hg hd hn).symm.toLinearMap.comp (gradedMul k K n z)

theorem parameter_normalized (hg : genus k K = 1) {x : K}
    (hd : 0 < deg k K (polarDivisor k K x)) {n : ℕ} (hn : 0 < n)
    (z : V k K x 1) (y : Gr k K x n) :
    gradedMul k K n (parameter k K x) (normalized k K hg hd hn z y) =
      gradedMul k K n z y :=
  (parameterEquiv k K hg hd hn).apply_symm_apply _

theorem normalized_parameter (hg : genus k K = 1) {x : K}
    (hd : 0 < deg k K (polarDivisor k K x)) {n : ℕ} (hn : 0 < n) :
    normalized k K hg hd hn (parameter k K x) = 1 := by
  apply LinearMap.ext
  intro y
  exact (parameterEquiv k K hg hd hn).symm_apply_apply y

theorem normalized_commute (hg : genus k K = 1) {x : K}
    (hd : 0 < deg k K (polarDivisor k K x)) {n : ℕ} (hn : 0 < n)
    (z w : V k K x 1) :
    Commute (normalized k K hg hd hn z) (normalized k K hg hd hn w) := by
  apply LinearMap.ext
  intro y
  change normalized k K hg hd hn z (normalized k K hg hd hn w y) =
    normalized k K hg hd hn w (normalized k K hg hd hn z y)
  apply parameter_injective k K x n
  apply parameter_injective k K x (n+1)
  rw [parameter_normalized, parameter_normalized, gradedMul_comm k K n _ z,
    gradedMul_comm k K n _ w, parameter_normalized, parameter_normalized,
    gradedMul_comm k K n z w]

end MO21003.PoleFiltration

namespace MO21003.PoleFiltration

open scoped TensorProduct

open scoped IsMulCommutative in
/-- Commuting endomorphisms, one of which is the identity, give an invertible
weighted combination over the full constant field extension. -/
theorem weighted_end_bijective {k K E ι : Type} [Field k] [Field K] [CharZero k]
    [Algebra k K] [IsFullConstantField k K] [Fintype ι] [AddCommGroup E]
    [Module k E] [FiniteDimensional k E] {a : ι → K} (ha : LinearIndependent k a)
    (T : ι → Module.End k E) (hT : ∀ i j, Commute (T i) (T j)) (j : ι) (hj : T j = 1) :
    Function.Bijective (∑ i, a i • (T i).baseChange K : Module.End K (K ⊗[k] E)) := by
  let C := Algebra.adjoin k (Set.range T)
  have hp : (Set.range T).Pairwise Commute := by
    rintro _ ⟨i,rfl⟩ _ ⟨l,rfl⟩ _
    exact hT i l
  have : IsMulCommutative C := Algebra.isMulCommutative_adjoin k hp
  let u : ι → C := fun i => ⟨T i, Algebra.subset_adjoin (Set.mem_range_self i)⟩
  have hu : u j = 1 := Subtype.ext hj
  have hc (z : K) (hz : IsAlgebraic k z) : z ∈ Set.range (algebraMap k K) := by
    obtain ⟨c,hc⟩ := IsFullConstantField.algebraic_mem z hz
    exact ⟨c,hc.symm⟩
  let φ : K ⊗[k] C →ₐ[K] Module.End K (K ⊗[k] E) :=
    Algebra.TensorProduct.lift (Algebra.ofId K _)
      ((Module.End.baseChangeHom k K E).comp C.val) (fun _ _ => Algebra.commutes _ _)
  have hv := (graded_unit hc ha u j hu).map φ
  have he (i : ι) : φ (a i ⊗ₜ[k] u i) = a i • (T i).baseChange K := by
    exact (Algebra.smul_def (a i) ((T i).baseChange K)).symm
  rw [map_sum] at hv
  simp only [he] at hv
  refine Function.bijective_iff_has_inverse.mpr ⟨hv.unit.inv, ?_, ?_⟩
  · exact fun y => DFunLike.congr_fun hv.unit.inv_mul y
  · exact fun y => DFunLike.congr_fun hv.unit.mul_inv y

variable (k K : Type) [Field k] [Field K]
    [Algebra k K] [Algebra k[X] K] [Algebra k⟮X⟯ K]
    [IsScalarTower k k[X] K] [IsScalarTower k[X] k⟮X⟯ K]
    [_root_.FunctionField k K] [Algebra.IsSeparable k⟮X⟯ K]
    {ι : Type} [Fintype ι]

/-- The induced action of the weighted sum on successive graded pieces. -/
def weighted {x : K} (n : ℕ) (a : ι → K) (z : ι → V k K x 1) :
    K ⊗[k] Gr k K x n →ₗ[K] K ⊗[k] Gr k K x (n+1) :=
  ∑ i, a i • (gradedMul k K n (z i)).baseChange K

theorem weighted_comm {x : K} (n : ℕ) (a : ι → K) (z : ι → V k K x 1)
    (w : V k K x 1) (y : K ⊗[k] Gr k K x n) :
    weighted k K (n+1) a z ((gradedMul k K n w).baseChange K y) =
      (gradedMul k K (n+1) w).baseChange K (weighted k K n a z y) := by
  simp only [weighted, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul]
  apply Finset.sum_congr rfl
  intro i _
  have h : (gradedMul k K (n+1) (z i)).comp (gradedMul k K n w) =
      (gradedMul k K (n+1) w).comp (gradedMul k K n (z i)) :=
    LinearMap.ext (gradedMul_comm k K n (z i) w)
  have hh := congrArg (LinearMap.baseChange K) h
  rw [LinearMap.baseChange_comp, LinearMap.baseChange_comp] at hh
  exact congrArg (a i • ·) (DFunLike.congr_fun hh y)

variable [IsFullConstantField k K] [CharZero k]

/-- The weighted action is an isomorphism on grades G₂ and higher. -/
theorem weighted_bijective (hg : genus k K = 1) {x : K}
    (hd : 0 < deg k K (polarDivisor k K x)) {n : ℕ} (hn : 0 < n)
    {a : ι → K} (ha : LinearIndependent k a) (z : ι → V k K x 1)
    (j : ι) (hj : z j = parameter k K x) :
    Function.Bijective (weighted k K n a z) := by
  let T (i : ι) := normalized k K hg hd hn (z i)
  have hT := weighted_end_bijective ha T
    (fun i l => normalized_commute k K hg hd hn (z i) (z l)) j
    (by unfold T; rw [hj]; exact normalized_parameter k K hg hd hn)
  let e := parameterEquiv k K hg hd hn
  let U : Module.End K (K ⊗[k] Gr k K x n) := ∑ i, a i • (T i).baseChange K
  have he : weighted k K n a z = (e.toLinearMap.baseChange K).comp U := by
    apply LinearMap.ext
    intro y
    simp only [weighted, U, LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply,
      map_sum, map_smul]
    apply Finset.sum_congr rfl
    intro i _
    have ht : e.toLinearMap.comp (T i) = gradedMul k K n (z i) :=
      LinearMap.ext (parameter_normalized k K hg hd hn (z i))
    rw [← ht, LinearMap.baseChange_comp, LinearMap.comp_apply]
  rw [he]
  exact (e.baseChange k K _ _).bijective.comp hT

/-- Use the parameter to carry the first grade injectively into the second. -/
theorem weighted_injective (hg : genus k K = 1) {x : K}
    (hd : 0 < deg k K (polarDivisor k K x)) (n : ℕ)
    {a : ι → K} (ha : LinearIndependent k a) (z : ι → V k K x 1)
    (j : ι) (hj : z j = parameter k K x) :
    Function.Injective (weighted k K n a z) := by
  have hi := (weighted_bijective k K hg hd (Nat.succ_pos n) ha z j hj).1
  have hx : Function.Injective ((gradedMul k K n (parameter k K x)).baseChange K) := by
    rw [LinearMap.baseChange_eq_ltensor]
    exact Module.Flat.lTensor_preserves_injective_linearMap _ (parameter_injective k K x n)
  intro y y' h
  apply hx
  apply hi
  rw [weighted_comm, weighted_comm, h]

end MO21003.PoleFiltration

namespace MO21003.PoleFiltration

open scoped TensorProduct

variable (k K : Type) [Field k] [Field K]
    [Algebra k K] [Algebra k[X] K] [Algebra k⟮X⟯ K]
    [IsScalarTower k k[X] K] [IsScalarTower k[X] k⟮X⟯ K]
    [_root_.FunctionField k K] [Algebra.IsSeparable k⟮X⟯ K]
    {ι : Type} [Fintype ι]

/-- The pole ring after extension of scalars from k to K. -/
abbrev B (x : K) := K ⊗[k] (poleRing k K x)

abbrev embed (x : K) (n : ℕ) : K ⊗[k] V k K x n →ₗ[K] B k K x :=
  (intoRing k K x n).baseChange K

/-- The extended pole filtration, as actual subspaces of B. -/
def Bₙ (x : K) (n : ℕ) : Submodule K (B k K x) :=
  LinearMap.range (embed k K x n)

theorem embed_injective (x : K) (n : ℕ) : Function.Injective (embed k K x n) :=
  Module.Flat.lTensor_preserves_injective_linearMap (M := K) _ (intoRing_injective k K x n)

theorem embed_inclusion (x : K) {n m : ℕ} (h : n ≤ m) (y : K ⊗[k] V k K x n) :
    embed k K x m ((Submodule.inclusion (mono k K x h)).baseChange K y) =
      embed k K x n y := by
  have he : (intoRing k K x m).comp (Submodule.inclusion (mono k K x h)) =
      intoRing k K x n := rfl
  have hh := congrArg (LinearMap.baseChange K) he
  rw [LinearMap.baseChange_comp] at hh
  exact DFunLike.congr_fun hh y

theorem mono_Bₙ (x : K) : Monotone (Bₙ k K x) := by
  intro n m h y hy
  obtain ⟨z,rfl⟩ := hy
  exact ⟨_, embed_inclusion k K x h z⟩

theorem exhaustive_Bₙ (x : K) (b : B k K x) : ∃ n, b ∈ Bₙ k K x n := by
  induction b using TensorProduct.inductionOn with
  | tmul c r =>
    obtain ⟨n,hn⟩ := r.property
    exact ⟨n, c ⊗ₜ[k] (⟨r.val,hn⟩ : V k K x n), rfl⟩
  | add y z hy hz =>
    obtain ⟨n,hn⟩ := hy
    obtain ⟨m,hm⟩ := hz
    exact ⟨max n m, Submodule.add_mem _ (mono_Bₙ k K x (le_max_left _ _) hn)
      (mono_Bₙ k K x (le_max_right _ _) hm)⟩

theorem finite_Bₙ (x : K) (n : ℕ) : FiniteDimensional K (Bₙ k K x n) := by
  unfold Bₙ
  infer_instance

theorem finrank_Bₙ [IsFullConstantField k K] (hg : genus k K = 1) {x : K}
    (hd : 0 < deg k K (polarDivisor k K x)) (n : ℕ) (hn : 0 < n) :
    Module.finrank K (Bₙ k K x n) = n * (deg k K (polarDivisor k K x)).toNat := by
  rw [Bₙ, LinearMap.finrank_range_of_inj (embed_injective k K x n),
    Module.finrank_baseChange, finrank_V k K hg hd hn]

theorem mul_injective [IsFullConstantField k K] [CharZero k] {x : K}
    {b : B k K x} (hb : b ≠ 0) : Function.Injective (fun c => b * c) := by
  have hc (y : K) (hy : IsAlgebraic k y) : y ∈ Set.range (algebraMap k K) := by
    obtain ⟨c,hc⟩ := IsFullConstantField.algebraic_mem y hy
    exact ⟨c,hc.symm⟩
  have := BaseChange.domain_subring hc (poleRing k K x).val Subtype.val_injective K
  let e := Algebra.TensorProduct.comm k K (poleRing k K x)
  have : IsDomain (B k K x) := Function.Injective.isDomain e e.injective
  exact fun _ _ h => mul_left_cancel₀ hb h

/-- Projection from a filtered piece to its top grade, after scalar extension. -/
abbrev proj (x : K) (n : ℕ) : K ⊗[k] V k K x (n+1) →ₗ[K] K ⊗[k] Gr k K x n :=
  (lower k K x n).mkQ.baseChange K

theorem proj_eq_zero_iff (x : K) (n : ℕ) (y : K ⊗[k] V k K x (n+1)) :
    proj k K x n y = 0 ↔ embed k K x (n+1) y ∈ Bₙ k K x n := by
  let i := Submodule.inclusion (mono k K x (Nat.le_succ n))
  have he : Function.Exact i (lower k K x n).mkQ := by
    intro v
    change Submodule.Quotient.mk v = (0 : Gr k K x n) ↔ ∃ w, i w = v
    rw [Submodule.Quotient.mk_eq_zero]
    constructor
    · exact fun hv => ⟨⟨v.val,hv⟩, rfl⟩
    · rintro ⟨w,rfl⟩
      exact w.property
  have hh : Function.Exact (i.baseChange K) (proj k K x n) :=
    Module.Flat.lTensor_exact K he
  rw [hh y]
  constructor
  · rintro ⟨w,rfl⟩
    exact ⟨w,(embed_inclusion k K x (Nat.le_succ n) w).symm⟩
  · rintro ⟨w,hw⟩
    exact ⟨w, embed_injective k K x (n+1) ((embed_inclusion k K x (Nat.le_succ n) w).trans hw)⟩

/-- The equation cutting out the residual algebra. -/
def F {x : K} (a : ι → K) (z : ι → V k K x 1) : B k K x :=
  ∑ i, a i ⊗ₜ[k] (intoRing k K x 1 (z i))

def filtered {x : K} (n : ℕ) (a : ι → K) (z : ι → V k K x 1) :
    K ⊗[k] V k K x n →ₗ[K] K ⊗[k] V k K x (n+1) :=
  ∑ i, a i • (filteredMul k K n (z i)).baseChange K

theorem proj_filtered {x : K} (n : ℕ) (a : ι → K) (z : ι → V k K x 1)
    (y : K ⊗[k] V k K x (n+1)) :
    proj k K x (n+1) (filtered k K (n+1) a z y) =
      weighted k K n a z (proj k K x n y) := by
  simp only [weighted, filtered, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul]
  apply Finset.sum_congr rfl
  intro i _
  have he : (lower k K x (n+1)).mkQ.comp (filteredMul k K (n+1) (z i)) =
      (gradedMul k K n (z i)).comp (lower k K x n).mkQ := by
    apply LinearMap.ext
    intro v
    rfl
  have hh := congrArg (LinearMap.baseChange K) he
  rw [LinearMap.baseChange_comp, LinearMap.baseChange_comp] at hh
  exact congrArg (a i • ·) (DFunLike.congr_fun hh y)

theorem embed_filtered {x : K} (n : ℕ) (a : ι → K) (z : ι → V k K x 1)
    (y : K ⊗[k] V k K x n) :
    embed k K x (n+1) (filtered k K n a z y) = F k K a z * embed k K x n y := by
  induction y using TensorProduct.inductionOn with
  | add y w hy hw => rw [map_add, map_add, map_add, mul_add, hy, hw]
  | tmul c v =>
    rw [mul_comm, F, Finset.mul_sum]
    simp only [filtered, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul]
    apply Finset.sum_congr rfl
    intro i _
    simp only [embed, LinearMap.baseChange_tmul, Algebra.TensorProduct.tmul_mul_tmul,
      TensorProduct.smul_tmul', smul_eq_mul]
    rw [mul_comm c]
    rfl

variable [IsFullConstantField k K] [CharZero k]

/-- A leading term in positive degree stays nonzero under multiplication by F. -/
theorem lower_of_mul_mem (hg : genus k K = 1) {x : K}
    (hd : 0 < deg k K (polarDivisor k K x)) {a : ι → K} (ha : LinearIndependent k a)
    (z : ι → V k K x 1) (j : ι) (hj : z j = parameter k K x)
    {n : ℕ} {b : B k K x} (hb : b ∈ Bₙ k K x (n+1))
    (hm : F k K a z * b ∈ Bₙ k K x (n+1)) : b ∈ Bₙ k K x n := by
  obtain ⟨y,rfl⟩ := hb
  change F k K a z * embed k K x (n+1) y ∈ _ at hm
  rw [← embed_filtered, ← proj_eq_zero_iff, proj_filtered] at hm
  apply (proj_eq_zero_iff k K x n y).mp
  apply weighted_injective k K hg hd n ha z j hj
  rw [map_zero]
  exact hm

/-- The entire filtration is strict for multiplication by F. -/
theorem mul_mem_iff (hg : genus k K = 1) {x : K}
    (hd : 0 < deg k K (polarDivisor k K x)) {a : ι → K} (ha : LinearIndependent k a)
    (z : ι → V k K x 1) (j : ι) (hj : z j = parameter k K x)
    (n : ℕ) (b : B k K x) :
    F k K a z * b ∈ Bₙ k K x (n+1) ↔ b ∈ Bₙ k K x n := by
  constructor
  · intro hm
    obtain ⟨m,hb⟩ := exhaustive_Bₙ k K x b
    induction m with
    | zero => exact mono_Bₙ k K x (Nat.zero_le n) hb
    | succ m ih =>
      by_cases h : n ≤ m
      · apply ih
        exact lower_of_mul_mem k K hg hd ha z j hj hb
          (mono_Bₙ k K x (Nat.succ_le_succ h) hm)
      exact mono_Bₙ k K x (Nat.lt_of_not_ge h) hb
  · rintro ⟨y,rfl⟩
    exact ⟨filtered k K n a z y, embed_filtered k K n a z y⟩

end MO21003.PoleFiltration
#print axioms MO21003.PoleFiltration.finrank_V
#print axioms MO21003.PoleFiltration.mul_cancel
#print axioms MO21003.PoleFiltration.isFractionRing
#print axioms MO21003.PoleFiltration.finrank_Gr
#print axioms MO21003.PoleFiltration.normalized_commute
#print axioms MO21003.PoleFiltration.weighted_end_bijective
#print axioms MO21003.PoleFiltration.weighted_bijective
#print axioms MO21003.PoleFiltration.weighted_injective
#print axioms MO21003.PoleFiltration.mul_injective
#print axioms MO21003.PoleFiltration.embed_filtered
#print axioms MO21003.PoleFiltration.mul_mem_iff
#print axioms MO21003.PoleFiltration.mono_Bₙ
#print axioms MO21003.PoleFiltration.exhaustive_Bₙ
#print axioms MO21003.PoleFiltration.finite_Bₙ
#print axioms MO21003.PoleFiltration.finrank_Bₙ
