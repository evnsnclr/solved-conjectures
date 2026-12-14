import Parameter
import CriticalValues

/-!
# Transfer from generic translates to every good member of a plane pencil

Here p(s,W) is monic in W, d is the scaling exponent, and the member at
u is p(s,W) - u s^d. The parameter polynomial Q(T,W) has been cleared of
parameter denominators. We descend its coefficients by interpolating at u+i.
-/

noncomputable section
open Polynomial

namespace MO21003
variable {F K Γ : Type*} [Field F] [Field K] [Algebra F K] [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation K Γ)

def pencilAt (p : F[X][X]) (d : ℕ) (s u : K) : K[X] :=
  member p s - C (u * s ^ d)

theorem pencilAt_monic {p : F[X][X]} (hm : p.Monic) (hd : p.natDegree ≠ 0)
    (d : ℕ) (s u : K) : (pencilAt p d s u).Monic := by
  have h0 : (member p s).natDegree ≠ 0 := by
    unfold member
    rwa [hm.natDegree_map]
  rw [pencilAt, Monic.def, leadingCoeff, natDegree_sub_C, coeff_sub, coeff_C, ite_eq_right h0, sub_zero]
  exact (hm.map (aeval s).toRingHom).coeff_natDegree

theorem pencilAt_degree {p : F[X][X]} (hm : p.Monic) (hd : p.natDegree ≠ 0)
    (d : ℕ) (s u : K) : (pencilAt p d s u).degree = p.natDegree := by
  rw [degree_eq_natDegree (pencilAt_monic hm hd d s u).ne_zero]
  unfold pencilAt member
  rw [natDegree_sub_C, hm.natDegree_map]

variable [IsAlgClosed K]

theorem StrictAdjoint.separable {s : K} {P p : K[X]} (h : StrictAdjoint v s P p) :
    p.Separable := by
  apply (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed K K _ _).mpr
  intro a
  rw [coe_aeval_eq_eval]
  exact or_iff_not_imp_left.mpr fun ha =>
    v.pos_iff.mp (zero_le.trans_lt (h a (not_not.mp ha)))

variable [CharZero F]
  (hF : ∀ t : F, t ≠ 0 → v (algebraMap F K t) = 1)

include hF in
omit [IsAlgClosed K] in
private theorem map_positive_nat (n : ℕ) (hn : 0 < n) : v (n : K) = 1 := by
  simpa using hF n (Nat.cast_ne_zero.mpr hn.ne')

include hF in
omit [IsAlgClosed K] [CharZero F] in
private theorem map_constant_le (a : F) : v (algebraMap F K a) ≤ 1 := by
  by_cases ha : a = 0
  · simp [ha]
  exact (hF a ha).le

include hF in
/-- Only the target parameter must avoid the exceptional residues. -/
theorem StrictAdjoint.pencil_transfer {p : F[X][X]} (hm : p.Monic) (hd : p.natDegree ≠ 0)
    (d : ℕ) {s u a : K} (hs : v s < 1) (hs0 : s ≠ 0)
    (hu : v u ≤ 1) (ha : v a ≤ 1) (hgood : v (aeval a (criticalCertificate p d)) = 1)
    {P : K[X]} (hdeg : P.degree < p.natDegree)
    (h : StrictAdjoint v s P (pencilAt p d s u)) :
    StrictAdjoint v s P (pencilAt p d s a) := by
  refine StrictAdjoint.transfer v (map_positive_nat v hF) (c := (a-u) * s^d) h
    (IsAlgClosed.splits _) (pencilAt_monic hm hd d s u) (h.separable v)
    (by rwa [pencilAt_degree hm hd]) ?_ (IsAlgClosed.splits _) ?_
  · unfold pencilAt
    rw [sub_mul, map_sub, sub_sub, add_sub_cancel]
  intro b hb
  rw [v.map_mul]
  exact (mul_le_of_le_one_left zero_le (v.map_sub_le ha hu)).trans
    (critical_value_bound v p hd d (map_constant_le v hF) ha hs hs0 hgood b hb)

include hF in
/-- Transfer each generic translate directly to the desired target, then
interpolate there. The shift values need no separate good-parameter test. -/
theorem StrictAdjoint.pencil_coeff {p : F[X][X]} (hm : p.Monic) (hd : p.natDegree ≠ 0)
    (d : ℕ) {s u a : K} (hs : v s < 1) (hs0 : s ≠ 0)
    (hu : v u ≤ 1) (ha : v a ≤ 1) (hgood : v (aeval a (criticalCertificate p d)) = 1)
    {Q : K[X][X]}
    (h : ∀ i : ℕ, let P := Q.eval (C (u + i))
                  P.degree < p.natDegree ∧ StrictAdjoint v s P (pencilAt p d s (u + i)))
    (n : ℕ) : StrictAdjoint v s (Q.coeff n) (pencilAt p d s a) := by
  apply StrictAdjoint.of_translates v (map_positive_nat v hF) hu _ n
  intro i
  have hi : v (i : K) ≤ 1 := by simpa using map_constant_le v hF (i : F)
  exact StrictAdjoint.pencil_transfer v hF hm hd d hs hs0 (v.map_add_le hu hi) ha hgood
    (h i).1 (h i).2

include hF in
/-- The same exceptional polynomial works for all valued extensions. -/
theorem StrictAdjoint.pencil_coeff_constant {p : F[X][X]} (hm : p.Monic) (hd : p.natDegree ≠ 0)
    (d : ℕ) {s u : K} (hs : v s < 1) (hs0 : s ≠ 0) (hu : v u ≤ 1)
    {Q : K[X][X]}
    (h : ∀ i : ℕ, let P := Q.eval (C (u + i))
                  P.degree < p.natDegree ∧ StrictAdjoint v s P (pencilAt p d s (u + i)))
    {a : F} (ha : (criticalCertificate p d).eval a ≠ 0)
    (n : ℕ) : StrictAdjoint v s (Q.coeff n) (pencilAt p d s (algebraMap F K a)) := by
  apply StrictAdjoint.pencil_coeff v hF hm hd d hs hs0 hu (map_constant_le v hF a) _ h n
  rw [aeval_algebraMap_apply_eq_algebraMap_eval]
  exact hF _ ha

theorem eventually_good_parameter {p : F[X][X]} (hm : p.Monic) (hd : p.natDegree ≠ 0)
    (d : ℕ) : ∀ᶠ a in Filter.cofinite, (criticalCertificate p d).eval a ≠ 0 :=
  eventually_eval_ne_zero_cofinite (criticalCertificate_ne_zero p hm hd d)


/-- A parameter transcendental after reduction. -/
def GenericResidue (F : Type*) [Field F] [Algebra F K] (u : K) : Prop :=
  ∀ f : F[X], f ≠ 0 → v (aeval u f) = 1

omit [IsAlgClosed K] [CharZero F] in
theorem GenericResidue.add_nat {u : K} (hu : GenericResidue v F u) (n : ℕ) :
    GenericResidue v F (u + n) := by
  intro f hf
  have h := hu (f.comp (X + C (n : F))) (comp_X_add_C_ne_zero_iff.mpr hf)
  simpa only [aeval_comp, map_add, aeval_X, aeval_C, map_natCast] using h

omit [IsAlgClosed K] [CharZero F] in
theorem GenericResidue.le_one {u : K} (hu : GenericResidue v F u) : v u ≤ 1 := by
  simpa using (hu X X_ne_zero).le

omit [IsAlgClosed K] [CharZero F] in
theorem GenericResidue.trivial {u : K} (hu : GenericResidue v F u) :
    ∀ a : F, a ≠ 0 → v (algebraMap F K a) = 1 := by
  intro a ha
  simpa using hu (C a) (C_ne_zero.mpr ha)

include hF in
/-- The same transfer in the original affine coordinates, without homogenizing. -/
theorem StrictAdjoint.affine_transfer {p : F[X][X]} (hm : p.Monic) (hd : p.natDegree ≠ 0)
    {x u a : K} (hx : 1 < v x) (hu : v u ≤ 1) (ha : v a ≤ 1)
    (hgood : v (aeval a (infinityCertificate p)) = 1)
    {P : K[X]} (hdeg : P.degree < p.natDegree)
    (h : StrictAdjoint v x P (member p x - C u)) :
    StrictAdjoint v x P (member p x - C a) := by
  have hm' : (member p x - C u).Monic := by
    simpa [pencilAt] using pencilAt_monic hm hd 0 x u
  have hd' : (member p x - C u).degree = p.natDegree := by
    simpa [pencilAt] using pencilAt_degree hm hd 0 x u
  refine StrictAdjoint.transfer v (map_positive_nat v hF) (c := a-u) h
    (IsAlgClosed.splits _) hm' (h.separable v) (by rwa [hd']) ?_ (IsAlgClosed.splits _) ?_
  · rw [map_sub, sub_sub, add_sub_cancel]
  intro b hb
  exact (v.map_sub_le ha hu).trans
    (critical_value_infinity v p hd (map_constant_le v hF) ha hx hgood b hb)

/-- Coefficient descent and transfer to every good target, for |x| > 1.
Here Q is a polynomial in the parameter with coefficients in K[Y]. -/
theorem StrictAdjoint.affine_coeff {p : F[X][X]} (hm : p.Monic) (hd : p.natDegree ≠ 0)
    {x u a : K} (hx : 1 < v x) (hu : GenericResidue v F u) (ha : v a ≤ 1)
    (hgood : v (aeval a (infinityCertificate p)) = 1) {Q : K[X][X]}
    (h : ∀ z, GenericResidue v F z → let P := Q.eval (C z)
          P.degree < p.natDegree ∧ StrictAdjoint v x P (member p x - C z))
    (n : ℕ) : StrictAdjoint v x (Q.coeff n) (member p x - C a) := by
  have hF' := hu.trivial v
  apply StrictAdjoint.of_translates v (map_positive_nat v hF') (hu.le_one v) _ n
  intro i
  have hi := hu.add_nat v i
  exact StrictAdjoint.affine_transfer v hF' hm hd hx (hi.le_one v) ha hgood (h _ hi).1 (h _ hi).2

theorem StrictAdjoint.affine_coeff_generic {p : F[X][X]} (hm : p.Monic) (hd : p.natDegree ≠ 0)
    {x u a : K} (hx : 1 < v x) (hu : GenericResidue v F u) (ha : GenericResidue v F a)
    {Q : K[X][X]} (h : ∀ z, GenericResidue v F z → let P := Q.eval (C z)
          P.degree < p.natDegree ∧ StrictAdjoint v x P (member p x - C z))
    (n : ℕ) : StrictAdjoint v x (Q.coeff n) (member p x - C a) :=
  StrictAdjoint.affine_coeff v hm hd hx hu (ha.le_one v)
    (ha _ (infinityCertificate_ne_zero hm hd)) h n

theorem StrictAdjoint.affine_coeff_constant {p : F[X][X]} (hm : p.Monic) (hd : p.natDegree ≠ 0)
    {x u : K} (hx : 1 < v x) (hu : GenericResidue v F u) {Q : K[X][X]}
    (h : ∀ z, GenericResidue v F z → let P := Q.eval (C z)
          P.degree < p.natDegree ∧ StrictAdjoint v x P (member p x - C z))
    {a : F} (ha : (infinityCertificate p).eval a ≠ 0)
    (n : ℕ) : StrictAdjoint v x (Q.coeff n) (member p x - C (algebraMap F K a)) := by
  apply StrictAdjoint.affine_coeff v hm hd hx hu (map_constant_le v (hu.trivial v) a) _ h n
  rw [aeval_algebraMap_apply_eq_algebraMap_eval]
  exact hu.trivial v _ ha

theorem eventually_good_infinity {p : F[X][X]} (hm : p.Monic) (hd : p.natDegree ≠ 0) :
    ∀ᶠ a in Filter.cofinite, (infinityCertificate p).eval a ≠ 0 :=
  eventually_eval_ne_zero_cofinite (infinityCertificate_ne_zero hm hd)

#print axioms StrictAdjoint.pencil_coeff_constant
#print axioms eventually_good_parameter
#print axioms StrictAdjoint.affine_coeff_constant
#print axioms StrictAdjoint.affine_coeff_generic
#print axioms eventually_good_infinity
end MO21003
