import Mathlib
import OAI.NumberTheory.ABC.HeightBounds
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Operations
import OAI.NumberTheory.Transcendence.Arith.Place.Value
import OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Ramification
import OAI.NumberTheory.Vojta.Unbounded.BelyiPolynomial
import OAI.NumberTheory.Vojta.Unbounded.HigherAbc.DegreeEstimate
import OAI.NumberTheory.Vojta.Unbounded.HigherAbc.ThreeTerms
import OAI.NumberTheory.Vojta.Unbounded.LinearForms.Bounds
import OAI.NumberTheory.Vojta.Unbounded.RadicalProperties

/-!
# Nonexistence of dense rational-distance sets in the Euclidean plane

The main theorem is `Ulam.plane_nonexistence`. This is the negation of
the unmodified statement of Formal Conjectures, Wikipedia/ErdosUlamProblem
(9097e2f90e66d2f6244209cb1c07f7120d17ec53), with its predicate unfolded.

We follow Hector Pasten, *Definability of Frobenius orbits and a result on
rational distance sets*, §§7–8, specializing to squares and conjugate pairs.
We use the normalization credited to Kemnitz, Belyi interpolation as in
Elkies, and OpenAI's proof of the number-field inequality via linear forms
at 0a7d702ba75db81ba09de7600adeefcd637588c1. See the accompanying proof
and verification notes for scope and attribution.
-/

section
open OAI.NumberTheory.Vojta.Unbounded Polynomial
namespace Ulam

/-- Apply the absolute branch of the linear forms theorem to three terms,
following Four/ExceptionOfHeightBounds.lean. -/
theorem absolute_triples : AbsoluteTriple :=
  absoluteTriple_of_computableExceptionalDegree
    (computableExceptionalDegree_of_forms LinearForms.uniformFormsBound (n := 2) le_rfl)

/-- A single field-dependent constant works for every affine input outside zero and one. -/
theorem affine_number_field (L : Type) [Field L] [NumberField L] (ε : ℝ) (hε : 0 < ε) :
    ∃ B : ℝ, ∀ t : L, t ≠ 0 → t ≠ 1 →
      tupleHeight ![t, 1 - t, -1] ≤ (1 + ε) * radical ![t, 1 - t, -1] + B := by
  obtain ⟨C, h⟩ := absolute_triples (1 + ε) (lt_add_of_pos_right _ hε) 1 one_pos
  refine ⟨C * cost 1 L, fun t ht0 ht1 => h L _ ?_ ?_⟩
  · simp [Fin.sum_univ_succ]
    ring
  · intro i
    fin_cases i
    · exact ht0
    · exact sub_ne_zero.mpr (Ne.symm ht1)
    · exact neg_ne_zero.mpr one_ne_zero

variable (L : Type) [Field L] [NumberField L]

/-- Descent of the marked zeros from the algebraic closure. The residual polynomial
has exactly the degree needed to budget extra preimages of zero and one. -/
theorem marked_fibres (s : Finset L) :
    ∃ (R E : ℚ[X]) (H : L[X]), 0 < R.natDegree ∧
      R * (R - 1) = derivative R * E ∧
      R * (R - 1) ∣ E ^ (R * (R - 1)).natDegree ∧
      E.map (algebraMap ℚ L) = (∏ b ∈ s, (X - C b)) * H ∧
      s.card + H.natDegree = R.natDegree + 1 := by
  classical
  let f : L →ₐ[ℚ] AlgebraicClosure ℚ := IsAlgClosed.lift
  obtain ⟨R, E, hr, hd, he, hdiv, hz⟩ := exists_belyi (s.image f)
  let G := E.map (algebraMap ℚ L)
  have hg : G.natDegree = R.natDegree + 1 :=
    (natDegree_map_eq_of_injective (algebraMap ℚ L).injective E).trans hd
  have hg0 : G ≠ 0 := ne_zero_of_natDegree_gt (by rw [hg]; exact Nat.succ_pos _)
  have hroots : s.val ≤ G.roots := by
    apply (Multiset.le_iff_subset s.nodup).2
    intro b hb
    apply (mem_roots hg0).2
    change eval b (E.map (algebraMap ℚ L)) = 0
    rw [← eval₂_eq_eval_map, ← aeval_def]
    have hf := hz (f b) (Finset.mem_image_of_mem f hb)
    rw [aeval_algHom_apply f b E] at hf
    exact f.injective (hf.trans (map_zero f).symm)
  obtain ⟨H, hH⟩ := (Multiset.prod_X_sub_C_dvd_iff_le_roots hg0 s.val).2 hroots
  refine ⟨R, E, H, hr, he, hdiv, hH, ?_⟩
  rw [hH] at hg hg0
  rw [natDegree_mul (left_ne_zero_of_mul hg0) (right_ne_zero_of_mul hg0),
    natDegree_multiset_prod_X_sub_C_eq_card] at hg
  exact hg

end Ulam
end

section
/-!
# A sufficient arithmetic non-density assertion

Work in a single number field embedded in the complex plane, which need only
contain the coordinates of the set and their conjugates.  Among 49 monomials
there is always a nontrivial relation at any 47 prescribed points.
-/
namespace Ulam

/-- A polynomial of bidegree at most (6,6). -/
noncomputable def q {K : Type} [Field K] (c : Fin 7 → Fin 7 → K) (x y : K) : K :=
  ∑ i, ∑ j, c i j * x ^ (i : ℕ) * y ^ (j : ℕ)

/-- Containment, up to finitely many exceptions, on an algebraic curve. -/
def Block : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (ι : L →+* ℂ) (S : Set L) (b : L → L),
    S.Infinite → (∀ x ∈ S, ι (b x) = star (ι x)) →
    (∀ x ∈ S, ∀ a ∈ S, ∃ r : L, (x - a) * (b x - b a) = r ^ 2) →
    ∃ c : Fin 7 → Fin 7 → L, c ≠ 0 ∧ {x | x ∈ S ∧ q c x (b x) ≠ 0}.Finite

end Ulam
end

section
/-!
# Polynomial independence on the complex plane

The graph of conjugation is Zariski dense in the affine plane over ℂ.
We need only polynomials of bidegree at most (6, 6). Extend along a real
translation first, then along an imaginary translation. Each extension is
the elementary identity theorem for polynomials in one variable.
-/

namespace Ulam
namespace Plane

open Polynomial

private theorem zero_of_nat (p : ℂ[X]) (h : ∀ n : ℕ, p.eval (n : ℂ) = 0) : p = 0 := by
  apply p.eq_of_infinite_eval_eq 0
  refine (Set.infinite_range_of_injective (Nat.cast_injective (R := ℂ))).mono ?_
  rintro _ ⟨n, rfl⟩
  exact (h n).trans eval_zero.symm

private theorem q_along (c : Fin 7 → Fin 7 → ℂ) (a b u v : ℂ)
    (h : ∀ n : ℕ, q c (a + n * u) (b + n * v) = 0) (t : ℂ) :
    q c (a + t * u) (b + t * v) = 0 := by
  let p : ℂ[X] := ∑ i, ∑ j, C (c i j) * (C a + X * C u) ^ (i : ℕ) *
    (C b + X * C v) ^ (j : ℕ)
  have he (s : ℂ) : p.eval s = q c (a + s * u) (b + s * v) := by
    simp only [p, q, eval_finsetSum, eval_mul, eval_pow, eval_C, eval_add, eval_X]
  have hp : p = 0 := zero_of_nat p fun n => (he n).trans (h n)
  rw [← he, hp, eval_zero]

theorem star_I_ne : star Complex.I ≠ Complex.I := by
  rw [Complex.star_def, Complex.conj_I]
  intro he
  have := congrArg Complex.im he
  norm_num at this

private theorem q_all (c : Fin 7 → Fin 7 → ℂ) (h : ∀ z : ℂ, q c z (star z) = 0)
    (x y : ℂ) : q c x y = 0 := by
  have ht (a t : ℂ) : q c (a + t) (star a + t) = 0 := by
    simpa only [mul_one] using q_along c a (star a) 1 1
      (fun n => by simpa only [mul_one, star_add, star_natCast] using h (a + (n : ℂ))) t
  have hm (n : ℕ) : q c (x + n * 0) (x + n * (star Complex.I - Complex.I)) = 0 := by
    have hz := ht (n * Complex.I) (x - n * Complex.I)
    rw [star_mul, star_natCast] at hz
    convert hz using 2 <;> ring
  have hz := q_along c x x 0 (star Complex.I - Complex.I) hm
    ((y - x) / (star Complex.I - Complex.I))
  rw [mul_zero, add_zero, div_mul_cancel₀ _ (sub_ne_zero.mpr star_I_ne), add_sub_cancel] at hz
  exact hz

private theorem coeffs_zero (d : Fin 7 → ℂ)
    (h : ∀ x : ℂ, (∑ i, d i * x ^ (i : ℕ)) = 0) (i : Fin 7) : d i = 0 := by
  have hp : (∑ j, C (d j) * X ^ (j : ℕ) : ℂ[X]) = 0 := by
    apply Polynomial.zero_of_eval_zero
    intro x
    simpa [eval_finsetSum] using h x
  have he := congrArg (fun p : ℂ[X] => p.coeff (i : ℕ)) hp
  simpa [finsetSum_coeff, coeff_C_mul_X_pow, Fin.val_inj] using he

theorem q_zero (c : Fin 7 → Fin 7 → ℂ) (h : ∀ z : ℂ, q c z (star z) = 0) :
    c = 0 := by
  funext i j
  apply coeffs_zero (c i) _ j
  intro y
  apply coeffs_zero (fun k => ∑ l, c k l * y ^ (l : ℕ)) _ i
  intro x
  simp only [Finset.sum_mul]
  rw [← q_all c h x y]
  unfold q
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  ring

end Plane
end Ulam
end

section
/-!
# Putting a rational-distance set into one number field

Use a rationally scaled similarity, as in the classical normal form of
Kemnitz. Polarization and one nonreal anchor put all points and their
complex conjugates in the simple extension generated by the anchor.
-/

namespace Ulam
namespace Plane

/-- Squared distances in the complex plane, with rational square roots. -/
def SqDist (T : Set ℂ) : Prop :=
  ∀ z ∈ T, ∀ w ∈ T, ∃ r : ℚ, (z - w) * (star z - star w) = (r : ℂ) ^ 2

theorem normalize {S : Set ℂ} (hd : Dense S)
    (hS : S.Pairwise fun z w => dist z w ∈ Set.range (Rat.cast : ℚ → ℝ)) :
    ∃ T : Set ℂ, Dense T ∧ (0 : ℂ) ∈ T ∧ (1 : ℂ) ∈ T ∧ SqDist T := by
  obtain ⟨o, ho⟩ := hd.nonempty
  obtain ⟨e, he, heo⟩ := (hd.sdiff_singleton o).nonempty
  have hn : e - o ≠ 0 := sub_ne_zero.mpr heo
  let f : ℂ → ℂ := fun z => (z - o) / (e - o)
  have hf : Function.Surjective f := by
    intro z
    exact ⟨z * (e - o) + o, by simp only [f, add_sub_cancel_right, mul_div_cancel_right₀ _ hn]⟩
  refine ⟨f '' S, hf.denseRange.dense_image (by unfold f; fun_prop) hd,
    ⟨o, ho, by simp [f]⟩, ⟨e, he, div_self hn⟩, ?_⟩
  rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩
  by_cases hzw : z = w
  · subst w
    exact ⟨0, by simp⟩
  obtain ⟨r, hr⟩ := hS hz hw hzw
  obtain ⟨s, hs⟩ := hS he ho heo
  have hd' : ‖f z - f w‖ = ((r / s : ℚ) : ℝ) := by
    dsimp [f]
    rw [← sub_div, sub_sub_sub_cancel_right, norm_div,
      ← dist_eq_norm, ← dist_eq_norm, ← hr, ← hs, Rat.cast_div]
  refine ⟨r / s, ?_⟩
  rw [← star_sub, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    hd', Complex.ofReal_pow, Complex.ofReal_ratCast]

variable {T : Set ℂ}

private theorem norm_rat (hT : SqDist T) (h0 : (0 : ℂ) ∈ T) {z : ℂ} (hz : z ∈ T) :
    ∃ r : ℚ, z * star z = (r : ℂ) := by
  obtain ⟨r, hr⟩ := hT z hz 0 h0
  exact ⟨r ^ 2, by simpa using hr⟩

private theorem polar_rat (hT : SqDist T) (h0 : (0 : ℂ) ∈ T) {z w : ℂ}
    (hz : z ∈ T) (hw : w ∈ T) : ∃ r : ℚ, z * star w + star z * w = (r : ℂ) := by
  obtain ⟨a, ha⟩ := norm_rat hT h0 hz
  obtain ⟨b, hb⟩ := norm_rat hT h0 hw
  obtain ⟨d, hd⟩ := hT z hz w hw
  refine ⟨a + b - d ^ 2, ?_⟩
  push_cast
  rw [← ha, ← hb, ← hd]
  ring

private theorem trace_rat (hT : SqDist T) (h0 : (0 : ℂ) ∈ T) (h1 : (1 : ℂ) ∈ T)
    {z : ℂ} (hz : z ∈ T) : ∃ r : ℚ, z + star z = (r : ℂ) := by
  simpa using polar_rat hT h0 hz h1

open Polynomial in
private theorem integral_point (hT : SqDist T) (h0 : (0 : ℂ) ∈ T) (h1 : (1 : ℂ) ∈ T)
    {t : ℂ} (ht : t ∈ T) : IsIntegral ℚ t := by
  obtain ⟨s, hs⟩ := trace_rat hT h0 h1 ht
  obtain ⟨a, ha⟩ := norm_rat hT h0 ht
  refine ⟨X ^ 2 - (C s * X - C a), ?_, ?_⟩
  · apply monic_X_pow_sub
    refine lt_of_le_of_lt ((degree_sub_le _ _).trans
      (max_le (degree_C_mul_X_le s) (degree_C_le.trans zero_le_one))) ?_
    norm_num
  · change aeval t (X ^ 2 - (C s * X - C a)) = 0
    simp only [map_sub, map_mul, map_pow, aeval_X, aeval_C, eq_ratCast]
    rw [← hs, ← ha]
    ring

private theorem coordinates (hT : SqDist T) (h0 : (0 : ℂ) ∈ T) (h1 : (1 : ℂ) ∈ T)
    {t : ℂ} (ht : t ∈ T) (hn : star t ≠ t) (L : IntermediateField ℚ ℂ) (htL : t ∈ L)
    {z : ℂ} (hz : z ∈ T) : z ∈ L ∧ star z ∈ L := by
  obtain ⟨r, hr⟩ := trace_rat hT h0 h1 ht
  obtain ⟨s, hs⟩ := trace_rat hT h0 h1 hz
  obtain ⟨a, ha⟩ := polar_rat hT h0 hz ht
  have hst : star t ∈ L := by
    rw [show star t = r - t by rw [← hr]; ring]
    exact L.sub_mem (SubfieldClass.ratCast_mem L r) htL
  have hform : z = (a - s * t) / (star t - t) := by
    rw [eq_div_iff (sub_ne_zero.mpr hn), ← ha, ← hs]
    ring
  have hzL : z ∈ L := by
    rw [hform]
    exact L.div_mem (L.sub_mem (SubfieldClass.ratCast_mem L a)
      (L.mul_mem (SubfieldClass.ratCast_mem L s) htL)) (L.sub_mem hst htL)
  refine ⟨hzL, ?_⟩
  rw [show star z = s - z by rw [← hs]; ring]
  exact L.sub_mem (SubfieldClass.ratCast_mem L s) hzL

theorem common_field (hd : Dense T) (h0 : (0 : ℂ) ∈ T) (h1 : (1 : ℂ) ∈ T)
    (hT : SqDist T) :
    ∃ L : IntermediateField ℚ ℂ, NumberField L ∧ ∀ z ∈ T, z ∈ L ∧ star z ∈ L := by
  have : ∃ t ∈ T, star t ≠ t := by
    by_contra! h
    exact star_I_ne (hd.induction (P := fun z => star z = z) h
      (isClosed_eq continuous_star continuous_id) Complex.I)
  obtain ⟨t, ht, hn⟩ := this
  let L := IntermediateField.adjoin ℚ ({t} : Set ℂ)
  let : FiniteDimensional ℚ L :=
    IntermediateField.adjoin.finiteDimensional (integral_point hT h0 h1 ht)
  exact ⟨L, NumberField.of_module_finite ℚ L, fun _ hz => coordinates hT h0 h1 ht hn L
    (IntermediateField.mem_adjoin_simple_self ℚ t) hz⟩

end Plane
end Ulam
end

section
/-!
# The planar consequence of the arithmetic containment assertion

A similarity puts a dense rational-distance set and all its conjugates into
a common number field. The assertion `Block` then forces a polynomial to
vanish on the graph of complex conjugation, contradicting its coefficients.
-/

namespace Ulam
namespace Plane

theorem block_excludes_dense (h : Block) {L : Type} [Field L] [NumberField L]
    (ι : L →+* ℂ) (S : Set L) (b : L → L) (hd : Dense (ι '' S))
    (hb : ∀ x ∈ S, ι (b x) = star (ι x))
    (hs : ∀ x ∈ S, ∀ a ∈ S, ∃ r : L, (x - a) * (b x - b a) = r ^ 2) : False := by
  have hinf : S.Infinite := by
    intro hf
    obtain ⟨_, hx, hn⟩ := (hd.sdiff_finite (hf.image ι)).nonempty
    exact hn hx
  obtain ⟨c, hc, hf⟩ := h L ι S b hinf hb hs
  let d : Fin 7 → Fin 7 → ℂ := fun i j => ι (c i j)
  have hmap (x y : L) : ι (q c x y) = q d (ι x) (ι y) := by
    simp only [q, d, map_sum, map_mul, map_pow]
  have hcont : Continuous (fun z : ℂ => q d z (star z)) := by
    unfold q
    fun_prop
  have hall : ∀ z : ℂ, q d z (star z) = 0 := by
    refine (hd.sdiff_finite (hf.image ι)).induction (P := fun z => q d z (star z) = 0)
      ?_ (isClosed_eq hcont continuous_const)
    rintro _ ⟨⟨x, hx, rfl⟩, hn⟩
    have hx0 : q c x (b x) = 0 := by
      by_contra hne
      exact hn ⟨x, ⟨hx, hne⟩, rfl⟩
    rw [← hb x hx, ← hmap, hx0, map_zero]
  have hd0 := q_zero d hall
  apply hc
  funext i j
  apply ι.injective
  change d i j = ι 0
  rw [hd0, map_zero]
  rfl

end Plane

/-- The arithmetic containment assertion excludes a dense rational-distance set. -/
theorem no_dense (h : Block) :
    ¬ ∃ S : Set ℂ, Dense S ∧ S.Pairwise (fun z w => dist z w ∈ Set.range (Rat.cast : ℚ → ℝ)) := by
  classical
  rintro ⟨S, hd, hS⟩
  obtain ⟨T, hT, h0, h1, hsq⟩ := Plane.normalize hd hS
  obtain ⟨L, hL, hmem⟩ := Plane.common_field hT h0 h1 hsq
  let ι : L →+* ℂ := L.val.toRingHom
  let A : Set L := ι ⁻¹' T
  let b : L → L := fun x => if hx : ι x ∈ T then ⟨star (ι x), (hmem _ hx).2⟩ else 0
  have hb (x : L) (hx : x ∈ A) : ι (b x) = star (ι x) := by
    dsimp only [b]
    rw [dite_eq_left (show ι x ∈ T from hx)]
    rfl
  have him : Dense (ι '' A) := by
    refine hT.mono ?_
    intro z hz
    exact ⟨⟨z, (hmem z hz).1⟩, hz, rfl⟩
  refine Plane.block_excludes_dense h ι A b him hb ?_
  intro x hx a ha
  obtain ⟨r, hr⟩ := hsq (ι x) hx (ι a) ha
  refine ⟨(r : L), ι.injective ?_⟩
  rw [map_mul, map_sub, map_sub, hb x hx, hb a ha, map_pow, map_ratCast]
  exact hr

end Ulam
end

section
/-!
Polynomial height estimates for the arithmetic reduction. Heights and the averaging of
local inequalities use OpenAI's Transcendence.Arith library, especially Emb.Budget.
-/

open OAI.NumberTheory.Transcendence.Arith Polynomial
open OAI.NumberTheory.Transcendence.Arith.Emb Real

namespace Ulam

variable {K : Type} [Field K]

/-- The local logarithmic height of a single element, with 1 adjoined. -/
private noncomputable def ell (v : Emb K) (a : K) : ℝ :=
  v.logsAff (fun _ : Unit => a)

private lemma abv_ell (v : Emb K) (a : K) : v.abv a ≤ exp (ell v a) :=
  v.abv_le_exp_logsAff (x := fun _ : Unit => a) Set.finite_range_const ()

private lemma ell_nonneg (v : Emb K) (a : K) : 0 ≤ ell v a :=
  v.logsAff_nonneg Set.finite_range_const

/-- One local bound serves for both a polynomial and its lower-degree terms. -/
private lemma partial_sum_bound (v : Emb K) (P : K[X]) (a : K) (n : ℕ) :
    v.abv (∑ i ∈ Finset.range n, P.coeff i * a ^ i) ≤
      exp (v.arch (log n) + v.logsAff P.coeff + ((n : ℝ) - 1) * ell v a) := by
  rw [add_assoc]
  refine v.abv_sum_le_of_card (by rw [Finset.card_range]; exact le_exp_log _) ?_
  intro i hi
  have hii : (i : ℝ) ≤ (n : ℝ) - 1 := by
    rw [le_sub_iff_add_le]
    exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hi)
  refine v.abv_mul_le (v.abv_le_exp_logsAff P.finite_range_coeff i) ?_
  exact (v.abv_pow_le (abv_ell v a) i).trans
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_right hii (ell_nonneg v a)))

/-- If the local remainder dominates, the input itself has bounded local height. -/
private lemma absorb_remainder {d t r A B C : ℝ} (hd : 1 ≤ d) (hr : 0 ≤ r)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (h : d * t ≤ A + max r (B + (d - 1) * t) + C) :
    d * t ≤ r + d * (A + B + C) := by
  rcases le_total (B + (d - 1) * t) r with hmax | hmax
  · rw [max_eq_left hmax] at h
    have hmul : A + B + C ≤ d * (A + B + C) :=
      le_mul_of_one_le_left (by positivity) hd
    linarith
  · rw [max_eq_right hmax] at h
    have ht : t ≤ A + B + C := by linarith
    exact (mul_le_mul_of_nonneg_left ht (zero_le_one.trans hd)).trans
      (le_add_of_nonneg_left hr)

private lemma power_lower (v : Emb K) (a : K) (d : ℕ) {M : ℝ} (hm : 0 ≤ M)
    (h : v.abv (a ^ d) ≤ exp M) : (d : ℝ) * ell v a ≤ M := by
  rcases le_total (v.abv a) 1 with ha | ha
  · have ht : ell v a ≤ 0 := v.logsAff_le le_rfl (fun _ => by rwa [exp_zero])
    exact (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg d) ht).trans hm
  · have ha' := zero_lt_one.trans_le ha
    have ht : ell v a ≤ log (v.abv a) :=
      v.logsAff_le (log_nonneg ha) (fun _ => by rw [exp_log ha'])
    rw [map_pow] at h
    have hl := (log_le_iff_le_exp (pow_pos ha' d)).mpr h
    rw [log_pow] at hl
    exact (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg d)).trans hl

private lemma local_lower (P : K[X]) (hp : 0 < P.natDegree) (v : Emb K) (a : K) :
    v.abv (a ^ P.natDegree) ≤
      exp (ell v (P.eval a) + (P.natDegree : ℝ) *
        (v.arch (log 2) + (v.arch (log P.natDegree) + v.logsAff P.coeff) +
          ell v P.leadingCoeff⁻¹)) := by
  have htop : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hp)
  have he :
      a ^ P.natDegree =
        (P.eval a - ∑ i ∈ Finset.range P.natDegree, P.coeff i * a ^ i) * P.leadingCoeff⁻¹ := by
    rw [eval_eq_sum_range, Finset.sum_range_succ, coeff_natDegree, add_sub_cancel_left,
      mul_comm P.leadingCoeff, mul_assoc, mul_inv_cancel₀ htop, mul_one]
  have hA := v.arch_nonneg (log_nonneg (by norm_num : (1 : ℝ) ≤ 2))
  have hB := add_nonneg (v.arch_nonneg (log_natCast_nonneg P.natDegree))
    (v.logsAff_nonneg P.finite_range_coeff)
  have hC := ell_nonneg v P.leadingCoeff⁻¹
  have hr := ell_nonneg v (P.eval a)
  refine (v.abv_pow_le (abv_ell v a) P.natDegree).trans (exp_le_exp.mpr ?_)
  refine absorb_remainder (by exact_mod_cast hp : (1 : ℝ) ≤ P.natDegree) hr hA hB hC ?_
  refine power_lower v a P.natDegree
    (add_nonneg (add_nonneg hA (hr.trans (le_max_left ..))) hC) ?_
  rw [he]
  exact v.abv_mul_le (v.abv_sub_le
    ((abv_ell v (P.eval a)).trans (exp_le_exp.mpr (le_max_left ..)))
    ((partial_sum_bound v P a P.natDegree).trans (exp_le_exp.mpr (le_max_right ..))))
    (abv_ell v P.leadingCoeff⁻¹)

variable [NumberField K]

private lemma budget_ell (a : K) : Budget (fun v => ell v a) (height a) :=
  budget_logsAff Set.finite_range_const

theorem poly_upper (P : K[X]) :
    ∃ C : ℝ, ∀ a : K, height (P.eval a) ≤ (P.natDegree : ℝ) * height a + C := by
  refine ⟨log ((P.natDegree + 1 : ℕ) : ℝ) + affineHeight P.coeff, fun a => ?_⟩
  rw [add_comm]
  refine (((budget_arch (log_natCast_nonneg (P.natDegree + 1))).add
    (budget_logsAff P.finite_range_coeff)).add
    ((budget_ell a).mul (Nat.cast_nonneg P.natDegree))).aff (fun v _ => ?_)
  rw [eval_eq_sum_range]
  simpa only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right] using
    partial_sum_bound v P a (P.natDegree + 1)

theorem poly_lower (P : K[X]) (hp : 0 < P.natDegree) :
    ∃ C : ℝ, ∀ a : K, (P.natDegree : ℝ) * height a ≤ height (P.eval a) + C := by
  refine ⟨(P.natDegree : ℝ) * (log 2 + (log P.natDegree + affineHeight P.coeff) +
    height P.leadingCoeff⁻¹), fun a => ?_⟩
  rw [← height_pow]
  have budget := ((budget_arch (log_nonneg (by norm_num : (1 : ℝ) ≤ 2))).add
    ((budget_arch (log_natCast_nonneg P.natDegree)).add
      (budget_logsAff P.finite_range_coeff))).add (budget_ell P.leadingCoeff⁻¹)
  exact ((budget_ell (P.eval a)).add (budget.mul (Nat.cast_nonneg P.natDegree))).aff
    (fun v _ => local_lower P hp v a)

/-- Bounding the degrees separately avoids losing a factor of two in the height estimate. -/
theorem q_upper (c : Fin 7 → Fin 7 → K) :
    ∃ C : ℝ, ∀ x y : K, height (q c x y) ≤ 6 * (height x + height y) + C := by
  let s := (Finset.univ : Finset (Fin 7))
  let b := log (s.card : ℝ)
  let f := Function.uncurry c
  have hf := Set.finite_range f
  refine ⟨b + (b + affineHeight f), fun x y => ?_⟩
  rw [add_comm, add_assoc, add_assoc]
  have hb : 0 ≤ b := log_natCast_nonneg s.card
  refine ((budget_arch hb).add ((budget_arch hb).add ((budget_logsAff hf).add
    (((budget_ell x).add (budget_ell y)).mul (by norm_num : (0 : ℝ) ≤ 6))))).aff ?_
  intro v _
  unfold q
  refine v.abv_sum_le (fun i _ => v.abv_sum_le (fun j _ => ?_))
  have hi : (i.val : ℝ) ≤ 6 := by exact_mod_cast (show i.val ≤ 6 by omega)
  have hj : (j.val : ℝ) ≤ 6 := by exact_mod_cast (show j.val ≤ 6 by omega)
  refine (v.abv_mul_le (v.abv_mul_le (v.abv_le_exp_logsAff hf (i,j))
    (v.abv_pow_le (abv_ell v x) i.val)) (v.abv_pow_le (abv_ell v y) j.val)).trans ?_
  apply exp_le_exp.mpr
  linarith [mul_le_mul_of_nonneg_right hi (ell_nonneg v x),
    mul_le_mul_of_nonneg_right hj (ell_nonneg v y)]

end Ulam
end

section
/-!
# Auxiliary polynomial and marked fibres

For Pasten's 47 pairs, use a rectangle of 49 monomials for interpolation.
The univariate factors come from OpenAI's marked Belyi polynomial, via the
fixed-field descent in `Ulam.marked_fibres`.
-/

open Polynomial

namespace Ulam

variable {K : Type} [Field K]

/-- Evaluating at 47 prescribed pairs imposes at most 47 linear constraints on
the 49 coefficients, even if some pairs coincide. -/
theorem interpolate (f g : Fin 47 → K) :
    ∃ c : Fin 7 → Fin 7 → K, c ≠ 0 ∧ ∀ i, q c (f i) (g i) = 0 := by
  let T : (Fin 7 → Fin 7 → K) →ₗ[K] (Fin 47 → K) :=
    { toFun := fun c i => q c (f i) (g i)
      map_add' := by
        intro c d
        funext i
        simp only [q, Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := by
        intro r c
        funext i
        simp only [q, Pi.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum, mul_assoc] }
  have ht : LinearMap.ker T ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    rw [Module.finrank_pi K (ι := Fin 47),
      Module.finrank_pi_fintype K (M := fun _ : Fin 7 => Fin 7 → K)]
    norm_num [Module.finrank_pi]
  obtain ⟨c, hc, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ht
  exact ⟨c, hc0, fun i => congrFun (LinearMap.mem_ker.mp hc) i⟩

variable [NumberField K]

/-- A marked polynomial and its residual factor over the given field.
The derivative identity ensures that every zero of the residual factor
lies in the excluded fibres of R. -/
theorem marks (f : Fin 47 → K) (hf : Function.Injective f) :
    ∃ R H : K[X], 0 < R.natDegree ∧ 47 + H.natDegree = R.natDegree + 1 ∧
      (∃ n : ℕ, R * (R - 1) ∣ ((∏ i, (X - C (f i))) * H) ^ n) ∧
      (∀ x : K, R.eval x ≠ 0 → R.eval x ≠ 1 → H.eval x ≠ 0) := by
  classical
  obtain ⟨R, E, H, hR, hder, hdvd, hfac, hdeg⟩ :=
    Ulam.marked_fibres K (Finset.univ.image f)
  rw [Finset.prod_image hf.injOn] at hfac
  rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin] at hdeg
  have hr := natDegree_map_eq_of_injective (algebraMap ℚ K).injective R
  refine ⟨R.map (algebraMap ℚ K), H, hr.symm ▸ hR, ?_, ?_, ?_⟩
  · rw [hr]
    exact hdeg
  · refine ⟨(R * (R - 1)).natDegree, ?_⟩
    simpa only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_one,
      Polynomial.map_pow, hfac] using Polynomial.map_dvd (algebraMap ℚ K) hdvd
  · intro x hx₀ hx₁ hzero
    have hm := congrArg (fun P : ℚ[X] => P.map (algebraMap ℚ K)) hder
    simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_one, hfac] at hm
    have he := congrArg (Polynomial.eval x) hm
    simp only [eval_mul, eval_sub, eval_one, hzero, mul_zero] at he
    exact mul_ne_zero hx₀ (sub_ne_zero.mpr hx₁) he

end Ulam
end

section
/-!
# Local support of a marked abc triple

We work with the absolute values in OpenAI's arithmetic library. Outside a
finite set of places, divisibility forces every integral contact of the triple
to come from the residual factor or a prescribed mark. When both coordinates
meet the corresponding mark, the auxiliary polynomial vanishes in the residue
field. This is the square-case local comparison in Pasten, §§7–8, before the
use of parity. All exceptions depend only on the fixed polynomials and marks.
-/

open OAI.NumberTheory.Transcendence.Arith Filter Polynomial

namespace Ulam

variable {K : Type} [Field K]

section Congruence

variable {A : AbsoluteValue K ℝ} (hA : IsNonarchimedean A)

include hA

private lemma sub_bound {x y : K} (hx : A x ≤ 1) (hy : A y ≤ 1) :
    A (x - y) ≤ 1 := by
  rw [sub_eq_add_neg]
  exact (hA x (-y)).trans (max_le hx ((A.map_neg y).trans_le hy))

private lemma mul_close {x y a b : K} (hx : A x ≤ 1) (hb : A b ≤ 1)
    (hxa : A (x - a) < 1) (hyb : A (y - b) < 1) :
    A (x * y - a * b) < 1 := by
  rw [show x * y - a * b = x * (y - b) + (x - a) * b by ring]
  refine (hA _ _).trans_lt (max_lt ?_ ?_)
  · rw [map_mul]
    exact (mul_le_of_le_one_left (A.nonneg _) hx).trans_lt hyb
  · rw [map_mul]
    exact (mul_le_of_le_one_right (A.nonneg _) hb).trans_lt hxa

private lemma pow_close {x a : K} (hx : A x ≤ 1) (ha : A a ≤ 1)
    (hxa : A (x - a) < 1) (n : ℕ) : A (x ^ n - a ^ n) < 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact mul_close hA (by rw [map_pow]; exact pow_le_one₀ (A.nonneg x) hx) ha ih hxa

private lemma sum_small {ι : Type} [Fintype ι] [Nonempty ι]
    {f : ι → K} (hf : ∀ i, A (f i) < 1) : A (∑ i, f i) < 1 := by
  obtain ⟨i, _, hi⟩ := hA.finset_image_add_of_nonempty f Finset.univ_nonempty
  exact hi.trans_lt (hf i)

private lemma q_close {c : Fin 7 → Fin 7 → K} (hc : ∀ i j, A (c i j) ≤ 1)
    {x y a b : K} (hx : A x ≤ 1) (hy : A y ≤ 1) (ha : A a ≤ 1) (hb : A b ≤ 1)
    (hxa : A (x - a) < 1) (hyb : A (y - b) < 1) :
    A (q c x y - q c a b) < 1 := by
  unfold q
  rw [← Finset.sum_sub_distrib]
  refine sum_small hA fun i => ?_
  rw [← Finset.sum_sub_distrib]
  refine sum_small hA fun j => ?_
  rw [mul_assoc, mul_assoc, ← mul_sub, map_mul]
  refine (mul_le_of_le_one_left (A.nonneg _) (hc i j)).trans_lt ?_
  apply mul_close hA _ _ (pow_close hA hx ha hxa i) (pow_close hA hy hb hyb j)
  · rw [map_pow]
    exact pow_le_one₀ (A.nonneg x) hx
  · rw [map_pow]
    exact pow_le_one₀ (A.nonneg b) hb

end Congruence

variable [NumberField K]

/-- The exceptional places of a polynomial are independent of the input. -/
private lemma eventual_eval_bound (P : K[X]) :
    ∀ᶠ v : Place K in cofinite, ∀ x : K, v.abv x ≤ 1 → v.abv (P.eval x) ≤ 1 := by
  induction P using Polynomial.induction_on' with
  | add P T ihP ihT =>
    filter_upwards [Place.eventually_not_isInf (K := K), ihP, ihT] with v hv hP hT
    intro x hx
    rw [eval_add]
    exact (v.isNonarchimedean hv _ _).trans (max_le (hP x hx) (hT x hx))
  | monomial n a =>
    filter_upwards [Place.eventually_le_one a] with v ha
    intro x hx
    rw [eval_monomial, map_mul, map_pow]
    exact (mul_le_of_le_one_right (v.abv.nonneg a) (pow_le_one₀ (v.abv.nonneg x) hx)).trans ha

/-- A triple contact with integral coordinates is accounted for by H, by q, or
by an anchor where only the first coordinate meets its mark. -/
theorem good_support (R H : K[X]) (f g : Fin 47 → K) (c : Fin 7 → Fin 7 → K)
    (hQ : ∀ i, q c (f i) (g i) = 0)
    (hd : ∃ n : ℕ, R * (R - 1) ∣ ((∏ i, (X - C (f i))) * H) ^ n) :
    ∀ᶠ v : Place K in cofinite, ∀ x y : K, v.abv x ≤ 1 → v.abv y ≤ 1 →
      (v.abv (R.eval x) ≠ 1 ∨ v.abv (1 - R.eval x) ≠ 1) →
      v.abv (H.eval x) < 1 ∨ v.abv (q c x y) < 1 ∨
        ∃ i, v.abv (x - f i) < 1 ∧ v.abv (y - g i) = 1 := by
  obtain ⟨n, T, hT⟩ := hd
  have ef : ∀ᶠ v : Place K in cofinite, ∀ i, v.abv (f i) ≤ 1 :=
    eventually_all.mpr fun i => Place.eventually_le_one (f i)
  have eg : ∀ᶠ v : Place K in cofinite, ∀ i, v.abv (g i) ≤ 1 :=
    eventually_all.mpr fun i => Place.eventually_le_one (g i)
  have ec : ∀ᶠ v : Place K in cofinite, ∀ i j, v.abv (c i j) ≤ 1 :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => Place.eventually_le_one (c i j)
  filter_upwards [Place.eventually_not_isInf (K := K), eventual_eval_bound R,
    eventual_eval_bound T, ef, eg, ec] with v hv hR ht hf hg hc
  intro x y hx hy hit
  have hA := v.isNonarchimedean hv
  have hprod : v.abv (R.eval x * (R.eval x - 1)) < 1 := by
    have hr := hR x hx
    have hr' := sub_bound hA (show v.abv 1 ≤ 1 by simp) hr
    rw [map_mul, v.abv.map_sub (R.eval x) 1]
    rcases hit with h | h
    · exact (mul_le_of_le_one_right (v.abv.nonneg _) hr').trans_lt (lt_of_le_of_ne hr h)
    · exact (mul_le_of_le_one_left (v.abv.nonneg _) hr).trans_lt (lt_of_le_of_ne hr' h)
  have hpow : v.abv (((∏ i, (x - f i)) * H.eval x) ^ n) < 1 := by
    have he := congrArg (Polynomial.eval x) hT
    simp only [eval_pow, eval_mul, eval_prod, eval_sub, eval_X, eval_C, eval_one] at he
    rw [he, map_mul]
    exact (mul_le_of_le_one_right (v.abv.nonneg _) (ht x hx)).trans_lt hprod
  by_cases hH : v.abv (H.eval x) < 1
  · exact Or.inl hH
  obtain ⟨i, hi⟩ : ∃ i, v.abv (x - f i) < 1 := by
    by_contra! h
    rw [map_pow, map_mul, map_prod] at hpow
    exact hpow.not_ge (one_le_pow₀ (one_le_mul_of_one_le_of_one_le
      (Finset.one_le_prod₀ fun i _ => h i) (not_lt.mp hH)))
  rcases (sub_bound hA hy (hg i)).lt_or_eq with hj | hj
  · have h := q_close hA hc hx hy (hf i) (hg i) hi hj
    rw [hQ i, sub_zero] at h
    exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ⟨i, hi, hj⟩)

end Ulam
end

section
/-!
# Truncated counts from a square condition

Use the same degree-normalized means and local radical as the OpenAI
number-field triple theorem. At each finite place off a fixed finite set,
charge a radical hit to one of two poles, a zero of the residual polynomial,
a zero of the interpolant, or half the multiplicity of an anchor difference.
-/
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Vojta.Unbounded
open OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian
open Filter Real Polynomial
namespace Ulam

variable {K : Type} [Field K] [NumberField K]

/-- Local contribution to the absolute logarithmic height, before weighting. -/
noncomputable def posLog (z : K) (v : Place K) : ℝ := log (max (v.abv z) 1)

theorem posLog_nonneg (z : K) (v : Place K) : 0 ≤ posLog z v :=
  log_nonneg (le_max_right ..)

theorem posLog_mean (z : K) : Gauge.HasMean (posLog z) (height z) := by
  unfold posLog
  simpa only [div_one, map_one] using OAI.NumberTheory.ABC.hasMean_height_div z 1

theorem negLog_mean (z : K) : Gauge.HasMean (posLog z⁻¹) (height z) := by
  simpa only [height_inv] using posLog_mean z⁻¹

theorem step_le_posLog (v : Place K) (z : K) (h : 1 < v.abv z) :
    step v ≤ posLog z v := by
  cases v with
  | inf w => exact posLog_nonneg _ _
  | fin w =>
    change 1 < w.abv z at h
    have h' : w.step ≤ w.abv z := le_of_not_gt (fun hlt =>
      h.not_ge ((w.abv_lt_step_iff z).mp hlt))
    change step w.place ≤ _
    rw [step_eq_log w]
    exact log_le_log w.step_pos (h'.trans (le_max_left ..))

theorem step_le_negLog (v : Place K) (z : K) (hz : z ≠ 0) (h : v.abv z < 1) :
    step v ≤ posLog z⁻¹ v := by
  apply step_le_posLog
  rw [map_inv₀]
  exact (one_lt_inv₀ (v.abv.pos hz)).mpr h

/-- A unit times a square has even order. One hit costs at most half
the logarithmic contribution of this zero. -/
theorem square_cost (v : Place K) (z w : K) (hz : z ≠ 0) (hv : v.abv z < 1)
    (hw : v.abv w = 1) (hs : ∃ r : K, z * w = r ^ 2) :
    step v ≤ (1 / 2 : ℝ) * posLog z⁻¹ v := by
  obtain ⟨r, hr⟩ := hs
  have h : v.abv z = v.abv r ^ 2 := by
    simpa only [map_mul, hw, mul_one, map_pow] using congrArg v.abv hr
  have hl : v.abv r < 1 := by
    by_contra! h'
    exact hv.not_ge (h.symm ▸ one_le_pow₀ h')
  have hr0 : r ≠ 0 := by
    intro h0
    rw [h0, map_zero, zero_pow (by decide : 2 ≠ 0)] at h
    exact (v.abv.pos hz).ne' h
  have he : posLog z⁻¹ v = 2 * posLog r⁻¹ v := by
    have hz1 : 1 < v.abv z⁻¹ := by
      rw [map_inv₀]
      exact (one_lt_inv₀ (v.abv.pos hz)).mpr hv
    have hr1 : 1 < v.abv r⁻¹ := by
      rw [map_inv₀]
      exact (one_lt_inv₀ (v.abv.pos hr0)).mpr hl
    unfold posLog
    rw [max_eq_left hz1.le, max_eq_left hr1.le, map_inv₀, map_inv₀, h, ← inv_pow, log_pow]
    norm_num
  rw [he]
  linarith only [step_le_negLog v r hr0 hl]

end Ulam
end

section
/-!
# The fixed cost outside the places of good reduction

A finitely supported error works simultaneously for all pairs. In the local
inequality, use the unit third coordinate to detect a radical contribution.
The normalized mean then gives a single constant independent of the point.
-/

open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Vojta.Unbounded
open OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian
open Filter Polynomial
namespace Ulam

variable {K : Type} [Field K] [NumberField K]

private noncomputable def chargeAt (f : Fin 47 → K) (c : Fin 7 → Fin 7 → K)
    (H : K[X]) (x y : K) (v : Place K) : ℝ :=
  posLog x v + posLog y v + posLog (H.eval x)⁻¹ v + posLog (q c x y)⁻¹ v +
    (1 / 2 : ℝ) * (∑ i, posLog (x - f i)⁻¹ v)

private theorem chargeAt_mean (f : Fin 47 → K) (c : Fin 7 → Fin 7 → K)
    (H : K[X]) (x y : K) :
    Gauge.HasMean (chargeAt f c H x y)
      (height x + height y + height (H.eval x) + height (q c x y) +
        (1 / 2 : ℝ) * (∑ i, height (x - f i))) := by
  have h := Gauge.hasMean_sum (s := Finset.univ)
    (f := fun i => posLog (x - f i)⁻¹) (m := fun i => height (x - f i))
    (fun i _ => negLog_mean (x - f i))
  exact ((((posLog_mean x).add (posLog_mean y)).add (negLog_mean (H.eval x))).add
    (negLog_mean (q c x y))).add (h.const_mul (1 / 2))

private theorem chargeAt_nonneg (f : Fin 47 → K) (c : Fin 7 → Fin 7 → K)
    (H : K[X]) (x y : K) (v : Place K) : 0 ≤ chargeAt f c H x y v :=
  add_nonneg (add_nonneg (add_nonneg (add_nonneg (posLog_nonneg ..) (posLog_nonneg ..))
    (posLog_nonneg ..)) (posLog_nonneg ..)) (mul_nonneg (by norm_num)
      (Finset.sum_nonneg fun _ _ => posLog_nonneg ..))

private theorem triple_unit (v : Place K) (t : K) (h₀ : v.abv t = 1)
    (h₁ : v.abv (1 - t) = 1) : localRad ![t, 1 - t, -1] v = 0 := by
  have h : ∀ i, v.abv (![t, 1 - t, -1] i) = 1 := by
    intro i
    fin_cases i <;> simp [h₀, h₁, v.abv.map_neg]
  exact localRad_eq_zero fun i j => (h i).trans (h j).symm

/-- The bound holds simultaneously for all admissible x,y at all good places. -/
private theorem local_bound (R H : K[X]) (f g : Fin 47 → K) (c : Fin 7 → Fin 7 → K)
    (hQ : ∀ i, q c (f i) (g i) = 0)
    (hd : ∃ n : ℕ, R * (R - 1) ∣ ((∏ i, (X - C (f i))) * H) ^ n) :
    ∀ᶠ v : Place K in cofinite, ∀ x y : K, H.eval x ≠ 0 → q c x y ≠ 0 →
      (∀ i, x ≠ f i) → (∀ i, ∃ r : K, (x - f i) * (y - g i) = r ^ 2) →
      localRad ![R.eval x, 1 - R.eval x, -1] v ≤ chargeAt f c H x y v := by
  filter_upwards [good_support R H f g c hQ hd] with v hv
  intro x y hH hq hf hs
  by_cases hit : v.abv (R.eval x) ≠ 1 ∨ v.abv (1 - R.eval x) ≠ 1
  case neg =>
    push Not at hit
    rw [triple_unit v _ hit.1 hit.2]
    exact chargeAt_nonneg ..
  refine (localRad_le ..).trans ?_
  have px := posLog_nonneg x v
  have py := posLog_nonneg y v
  have pH := posLog_nonneg (H.eval x)⁻¹ v
  have pq := posLog_nonneg (q c x y)⁻¹ v
  have ps : 0 ≤ ∑ i, posLog (x - f i)⁻¹ v := Finset.sum_nonneg fun _ _ => posLog_nonneg ..
  unfold chargeAt
  by_cases hx : v.abv x ≤ 1
  case neg => linarith only [step_le_posLog v x (not_le.mp hx), py, pH, pq, ps]
  by_cases hy : v.abv y ≤ 1
  case neg => linarith only [step_le_posLog v y (not_le.mp hy), px, pH, pq, ps]
  rcases hv x y hx hy hit with lh | lq | ⟨i, hz, hw⟩
  · linarith only [step_le_negLog v _ hH lh, px, py, pq, ps]
  · linarith only [step_le_negLog v _ hq lq, px, py, pH, ps]
  · have hu := square_cost v _ _ (sub_ne_zero.mpr (hf i)) hz hw (hs i)
    have hi : posLog (x - f i)⁻¹ v ≤ ∑ j, posLog (x - f j)⁻¹ v :=
      Finset.single_le_sum (f := fun j => posLog (x - f j)⁻¹ v)
        (fun _ _ => posLog_nonneg ..) (Finset.mem_univ i)
    linarith only [hu, hi, px, py, pH, pq]

/-- Count primes using a fixed exceptional set before varying the point. -/
theorem radical_bound (R H : K[X]) (f g : Fin 47 → K) (c : Fin 7 → Fin 7 → K)
    (hQ : ∀ i, q c (f i) (g i) = 0)
    (hd : ∃ n : ℕ, R * (R - 1) ∣ ((∏ i, (X - C (f i))) * H) ^ n) :
    ∃ B : ℝ, ∀ x y : K, R.eval x ≠ 0 → R.eval x ≠ 1 → H.eval x ≠ 0 →
      q c x y ≠ 0 → (∀ i, x ≠ f i) → (∀ i, ∃ r : K, (x - f i) * (y - g i) = r ^ 2) →
      radical ![R.eval x, 1 - R.eval x, -1] ≤ height x + height y + height (H.eval x) +
        height (q c x y) + (1 / 2 : ℝ) * (∑ i, height (x - f i)) + B := by
  let req (v : Place K) (b : ℝ) : Prop :=
    ∀ x y : K, H.eval x ≠ 0 → q c x y ≠ 0 →
      (∀ i, x ≠ f i) → (∀ i, ∃ r : K, (x - f i) * (y - g i) = r ^ 2) →
      localRad ![R.eval x, 1 - R.eval x, -1] v ≤ chargeAt f c H x y v + b
  have he : ∀ v, ∃ b, req v b := by
    intro v
    refine ⟨step v, ?_⟩
    intro x y _ _ _ _
    exact (localRad_le ..).trans (le_add_of_nonneg_left (chargeAt_nonneg ..))
  have hgood : ∀ᶠ v in cofinite, req v 0 := by
    filter_upwards [local_bound R H f g c hQ hd] with v hv
    simpa only [req, add_zero] using hv
  obtain ⟨E, hE, h⟩ := Gauge.exists_light_of_eventually he hgood
  refine ⟨Gauge.mean E, ?_⟩
  intro x y h₀ h₁ hH hq hf hs
  have ht : ∀ i, ![R.eval x, 1 - R.eval x, -1] i ≠ 0 := by
    intro i
    fin_cases i
    · exact h₀
    · exact sub_ne_zero.mpr (Ne.symm h₁)
    · exact neg_ne_zero.mpr one_ne_zero
  have hl : Gauge.Light (localRad ![R.eval x, 1 - R.eval x, -1]) := localRad_fin ht
  rw [radical_eq_mean]
  exact hl.hasMean.le ((chargeAt_mean f c H x y).add hE.hasMean)
    (fun v => h v x y hH hq hf hs)

end Ulam
end

section
/-!
# From a radical estimate to finiteness off the auxiliary curve

We use the OpenAI number-field abc theorem through the affine specialization above.
The marked-fiber argument follows Pasten, §§7–8. Here the two partial degrees
of the auxiliary polynomial are at most six, and we use 47 marks.
-/

open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Vojta.Unbounded Polynomial

namespace Ulam

variable {K : Type} [Field K] [NumberField K]

private lemma height_le_triple (t : K) :
    height t ≤ tupleHeight ![t, 1 - t, -1] := by
  let z : Fin 3 → K := ![t, 1 - t, -1]
  have hz : z 2 ≠ 0 := neg_ne_zero.mpr one_ne_zero
  have h := height_le_affineHeight (Set.finite_range (fun i => z i / z 2)) 0
  rw [affineHeight_ratios (Set.finite_range z) hz] at h
  rw [tupleHeight_eq]
  simpa [z, div_neg] using h

private lemma height_sum_shifts (f : Fin 47 → K) :
    ∃ C : ℝ, ∀ x : K, (∑ i, height (x - f i)) ≤ 47 * height x + C := by
  refine ⟨∑ i, (Real.log 2 + height (f i)), fun x => ?_⟩
  calc
    _ ≤ ∑ i, (height x + (Real.log 2 + height (f i))) :=
      Finset.sum_le_sum fun i _ => by linarith only [height_sub_le x (f i)]
    _ = _ := by simp [Finset.sum_add_distrib, nsmul_eq_mul]

private lemma northcott (K : Type) [Field K] [NumberField K] (C : ℝ) :
    {x : K | height x ≤ C}.Finite := by
  have hd : 0 < (Module.finrank ℚ K : ℝ) := by exact_mod_cast Module.finrank_pos
  refine (NumberField.finite_setOfPred_logHeight₁_le K (C * Module.finrank ℚ K)).subset ?_
  intro x hx
  change height x ≤ C at hx
  rw [height_eq] at hx
  exact (div_le_iff₀ hd).mp hx

/-- With abc parameter 1/D the difference is 15/2 + 17/(2D). -/
private lemma height_gap {D : ℝ} (hD : 0 < D) :
    1 ≤ D - (1 + 1 / D) * (D - 17 / 2) := by
  have he : D - (1 + 1 / D) * (D - 17 / 2) = 15 / 2 + 17 / (2 * D) := by
    field_simp
    ring
  rw [he]
  linarith only [show (0 : ℝ) < 17 / (2 * D) by positivity]

/-- The radical bound is the only local-to-global input required here. -/
theorem finite_off_curve (f : Fin 47 → K) (c : Fin 7 → Fin 7 → K) (R H : K[X])
    (hr : 0 < R.natDegree) (hd : 47 + H.natDegree = R.natDegree + 1)
    (S : Set K) (b : K → K) (hb : ∀ x ∈ S, height (b x) = height x)
    (hh : ∃ B : ℝ, ∀ x ∈ S, R.eval x ≠ 0 → R.eval x ≠ 1 → q c x (b x) ≠ 0 →
      radical ![R.eval x, 1 - R.eval x, -1] ≤
        height x + height (b x) + height (H.eval x) + height (q c x (b x)) +
          (1/2 : ℝ) * (∑ i, height (x - f i)) + B) :
    {x | x ∈ S ∧ q c x (b x) ≠ 0}.Finite := by
  let D : ℝ := R.natDegree
  have hD : 0 < D := Nat.cast_pos.mpr hr
  have hdeg : (H.natDegree : ℝ) = D - 46 := by
    rw [eq_sub_iff_add_eq]
    unfold D
    exact_mod_cast (show H.natDegree + 46 = R.natDegree by omega)
  obtain ⟨B, hB⟩ := hh
  obtain ⟨A, hA⟩ := Ulam.affine_number_field K (1 / D) (by positivity)
  obtain ⟨L, hL⟩ := poly_lower R hr
  obtain ⟨U, hU⟩ := poly_upper H
  obtain ⟨V, hV⟩ := q_upper c
  obtain ⟨W, hW⟩ := height_sum_shifts f
  let E := U + V + (1/2 : ℝ) * W + B
  refine (northcott K (max (L / D) ((1 + 1 / D) * E + A + L))).subset ?_
  rintro x ⟨hx, hq⟩
  change height x ≤ _
  have lower : D * height x ≤ height (R.eval x) + L := hL x
  -- The same lower bound covers both exceptional fibers.
  by_cases ht : R.eval x = 0 ∨ R.eval x = 1
  · refine le_trans ?_ (le_max_left ..)
    rw [le_div_iff₀ hD, mul_comm]
    rcases ht with ht | ht <;> simpa [ht] using lower
  obtain ⟨h0,h1⟩ := not_or.mp ht
  refine le_trans ?_ (le_max_right ..)
  have rad : radical ![R.eval x, 1 - R.eval x, -1] ≤ (D - 17 / 2) * height x + E := by
    have localBound := hB x hx h0 h1 hq
    have curve := hV x (b x)
    have residual := hU x
    rw [hb x hx] at localBound curve
    rw [hdeg] at residual
    unfold E
    linarith only [localBound, curve, residual, hW x]
  have abc := (height_le_triple (R.eval x)).trans (hA _ h0 h1)
  have upper := mul_le_mul_of_nonneg_left rad (show 0 ≤ 1 + 1 / D by positivity)
  have gap := mul_le_mul_of_nonneg_right (height_gap hD) (height_nonneg x)
  linarith only [lower, abc, upper, gap]

end Ulam
end

section
/-!
# The Erdős–Ulam contradiction

Choose 47 anchors in the same field, interpolate in bidegree (6,6), and
apply the marked-fiber estimate to the same first coordinates. The absolute
heights of a complex algebraic number and its conjugate are equal.
-/

open OAI.NumberTheory.Transcendence.Arith
namespace Ulam

/-- Pasten's obstruction on the graph of conjugation, using only the square case. -/
theorem algebraic_obstruction : Block := by
  intro L _ _ ι S b hS hb hs
  let : Infinite S := hS.to_subtype
  let e := Infinite.natEmbedding S
  let f : Fin 47 → L := fun i => (e i.val).val
  let g : Fin 47 → L := fun i => b (f i)
  have hf : Function.Injective f := fun _ _ h =>
    Fin.ext (e.injective (Subtype.ext h))
  have hfS (i : Fin 47) : f i ∈ S := (e i.val).property
  obtain ⟨c, hc, hQ⟩ := interpolate f g
  obtain ⟨R, H, hr, hdeg, hd, hH⟩ := marks f hf
  obtain ⟨B, hB⟩ := radical_bound R H f g c hQ hd
  have hh (x : L) (hx : x ∈ S) : height (b x) = height x := by
    rw [← height_map ι (b x), hb x hx, Complex.star_def,
      height_map (starRingEnd ℂ), height_map ι]
  refine ⟨c, hc, finite_off_curve f c R H hr hdeg S b hh ⟨B, ?_⟩⟩
  intro x hx ht hu hq
  refine hB x (b x) ht hu (hH x ht hu) hq ?_ (fun i => hs x hx (f i) (hfS i))
  intro i hi
  subst x
  exact hq (hQ i)

/-- Complex-plane formulation with the distinct-pair convention of Erdős #212. -/
theorem complex_nonexistence :
    ¬ ∃ S : Set ℂ, Dense S ∧ S.Pairwise (fun z w => dist z w ∈ Set.range (Rat.cast : ℚ → ℝ)) :=
  no_dense algebraic_obstruction

/-- Exact plane formulation, including the diagonal. -/
theorem plane_nonexistence :
    ¬ ∃ S : Set (EuclideanSpace ℝ (Fin 2)), Dense S ∧
      ∀ p ∈ S, ∀ q ∈ S, ∃ r : ℚ, dist p q = (r : ℝ) := by
  rintro ⟨S, hd, hr⟩
  let e := Complex.orthonormalBasisOneI.repr.symm
  apply complex_nonexistence
  refine ⟨e '' S, e.surjective.denseRange.dense_image e.continuous hd, ?_⟩
  rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ _
  obtain ⟨r, h⟩ := hr p hp q hq
  exact ⟨r, h.symm.trans (e.isometry.dist_eq p q).symm⟩

end Ulam
end
