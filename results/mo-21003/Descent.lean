import Mathlib.Tactic.Linarith
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Order.Filter.Germ.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Evaluation of a rational pair away from finitely many parameters

A rational function defines a germ of rational-valued functions for the
cofinite filter. Evaluating the two coordinates commutes with a polynomial
because the resulting ring homomorphisms agree on the variables.

Bresciani's descent specializes to two squarings for the fourth-power cover.
Artus KG's Serious Integers W12 (b33710ac) inspired the obstruction to a
section. We use parallel diagonals and a cofinite right inverse here.
-/

noncomputable section
open Filter Polynomial
namespace MO21003

abbrev Binary := MvPolynomial (Fin 2) ℚ
abbrev atPair (f : Binary) (p : ℚ × ℚ) := MvPolynomial.eval ![p.1,p.2] f
abbrev ev (t : ℚ) (r : RatFunc ℚ) : ℚ := RatFunc.eval (RingHom.id ℚ) t r

private theorem cofinite_nonzero {p : ℚ[X]} (h : p ≠ 0) :
    ∀ᶠ t in cofinite, p.eval t ≠ 0 :=
  (finite_setOfPred_isRoot h).compl_mem_cofinite

theorem regular (r : RatFunc ℚ) :
    ∀ᶠ t in (cofinite : Filter ℚ), r.denom.eval₂ (RingHom.id ℚ) t ≠ 0 :=
  cofinite_nonzero (RatFunc.denom_ne_zero r)

def Lift (f : Binary) (g : RatFunc ℚ) : Prop :=
  ∃ u v : RatFunc ℚ, MvPolynomial.aeval ![u, v] f = g

private def evGerm : RatFunc ℚ →+* Germ (cofinite : Filter ℚ) ℚ where
  toFun r := Germ.ofFun (fun t => ev t r)
  map_zero' := (Germ.coe_eq (g := fun _ => (0 : ℚ))).mpr
    (Eventually.of_forall fun t => RatFunc.eval_zero _ t)
  map_one' := (Germ.coe_eq (g := fun _ => (1 : ℚ))).mpr
    (Eventually.of_forall fun t => RatFunc.eval_one _ t)
  map_add' r s := (Germ.coe_eq (g := fun t => ev t r + ev t s)).mpr
    (((regular r).and (regular s)).mono fun t h => RatFunc.eval_add _ t h.1 h.2)
  map_mul' r s := (Germ.coe_eq (g := fun t => ev t r * ev t s)).mpr
    (((regular r).and (regular s)).mono fun t h => RatFunc.eval_mul _ t h.1 h.2)

theorem pair_eval (f : Binary) (u v : RatFunc ℚ) :
    ∀ᶠ t in (cofinite : Filter ℚ),
      ev t (MvPolynomial.aeval ![u,v] f) = atPair f (ev t u, ev t v) := by
  let φ : Binary →+* Germ (cofinite : Filter ℚ) ℚ :=
    (Germ.coeRingHom cofinite).comp
      (RingHom.pi fun t => MvPolynomial.eval ![ev t u, ev t v])
  have he : evGerm.comp (MvPolynomial.aeval (R := ℚ) ![u,v]).toRingHom = φ := by
    apply MvPolynomial.ringHom_ext' (Subsingleton.elim _ _)
    intro i
    change evGerm (MvPolynomial.aeval (R := ℚ) ![u,v] (MvPolynomial.X i)) =
      Germ.ofFun (fun t => MvPolynomial.eval ![ev t u, ev t v] (MvPolynomial.X i))
    simp only [MvPolynomial.aeval_X, MvPolynomial.eval_X]
    fin_cases i <;> rfl
  exact Germ.coe_eq.mp (RingHom.congr_fun he f)

theorem sq_cofinite : Tendsto (fun t : ℚ => t^2) cofinite cofinite := by
  have h := (X^2 : ℚ[X]).tendstoCofinite_of_natDegree_ne_zero (by simp)
  have he : (X^2 : ℚ[X]).eval = fun t : ℚ => t^2 := by funext t; simp
  exact he ▸ h.tendsto_cofinite

theorem ev_ext {r s : RatFunc ℚ} {φ : ℚ → ℚ} (hφ : Tendsto φ cofinite cofinite)
    (h : ∀ᶠ t in cofinite, ev (φ t) r = ev (φ t) s) : r = s := by
  refine Eq.trans ?_ (RatFunc.num_div_denom s)
  apply (RatFunc.num_mul_eq_mul_denom_iff (RatFunc.denom_ne_zero s)).mp
  by_contra hne
  have hne' := cofinite_nonzero (sub_ne_zero.mpr hne)
  obtain ⟨t, he, hr, hs, hn⟩ := (h.and ((hφ.eventually (regular r)).and
    ((hφ.eventually (regular s)).and (hφ.eventually hne')))).exists
  apply hn
  rw [eval_sub, eval_mul, eval_mul, sub_eq_zero]
  exact (div_eq_div_iff hr hs).mp he

def fraction (p q : ℚ[X]) : RatFunc ℚ :=
  algebraMap ℚ[X] (RatFunc ℚ) p / algebraMap ℚ[X] (RatFunc ℚ) q

theorem eval_fraction (p q : ℚ[X]) (hq : q ≠ 0) :
    ∀ᶠ t in (cofinite : Filter ℚ), ev t (fraction p q) = p.eval t / q.eval t := by
  filter_upwards [regular (fraction p q), cofinite_nonzero hq] with t h1 h2
  apply (div_eq_div_iff h1 h2).mpr
  have hm := (RatFunc.num_mul_eq_mul_denom_iff (x := fraction p q) (p := p) hq).mpr rfl
  have hx := congrArg (Polynomial.eval t) hm
  rw [eval_mul, eval_mul] at hx
  exact hx

private theorem parts (p : ℚ[X]) :
    ∃ A B : ℚ[X], ∀ t : ℚ, p.eval t = A.eval (t^2) + t * B.eval (t^2) := by
  induction p using Polynomial.induction_on with
  | C a => exact ⟨C a, 0, by simp⟩
  | add p q hp hq =>
    obtain ⟨a,b,ha⟩ := hp
    obtain ⟨c,d,hc⟩ := hq
    refine ⟨a+c,b+d,fun t => ?_⟩
    rw [eval_add, eval_add, eval_add, ha, hc]
    ring
  | monomial n a h =>
    obtain ⟨b,c,hb⟩ := h
    refine ⟨X*c,b,fun t => ?_⟩
    rw [pow_succ, ← mul_assoc, eval_mul, hb, eval_mul, eval_X, eval_X]
    ring

private theorem symm_poly (p : ℚ[X]) :
    ∃ a : ℚ[X], ∀ t : ℚ, a.eval (t^2) = p.eval t + p.eval (-t) := by
  obtain ⟨a,b,h⟩ := parts p
  refine ⟨a+a, fun t => ?_⟩
  rw [eval_add, h t, h (-t), neg_sq]
  ring

/-- An even rational function descends through the square map.
All identities at specializations allow finitely many poles. -/
theorem descend_even (r : RatFunc ℚ)
    (h : ∀ᶠ t in (cofinite : Filter ℚ), ev t r = ev (-t) r) :
    ∃ s : RatFunc ℚ, ∀ᶠ t in (cofinite : Filter ℚ), ev (t^2) s = ev t r := by
  obtain ⟨A,hA⟩ := symm_poly (r.num * r.denom.comp (-X))
  obtain ⟨B,hB⟩ := symm_poly (r.denom * r.denom.comp (-X))
  simp only [eval_mul, eval_comp, eval_neg, eval_X, neg_neg] at hA hB
  have hn : Tendsto (fun t : ℚ => -t) cofinite cofinite :=
    (neg_injective (G := ℚ)).tendsto_cofinite
  have good : ∀ᶠ t in (cofinite : Filter ℚ), B.eval (t^2) ≠ 0 := by
    filter_upwards [regular r, hn.eventually (regular r)] with t ht hm
    change r.denom.eval t ≠ 0 at ht
    change r.denom.eval (-t) ≠ 0 at hm
    rw [hB, mul_comm (r.denom.eval (-t)), ← two_mul]
    exact mul_ne_zero two_ne_zero (mul_ne_zero ht hm)
  have hb : B ≠ 0 := by
    obtain ⟨t,ht⟩ := good.exists
    rintro rfl
    exact ht eval_zero
  refine ⟨fraction A B, ?_⟩
  filter_upwards [h, regular r, hn.eventually (regular r), good,
    sq_cofinite.eventually (eval_fraction A B hb)] with t he ht hm hd hf
  have hc : r.num.eval t * r.denom.eval (-t) = r.num.eval (-t) * r.denom.eval t :=
    (div_eq_div_iff ht hm).mp he
  rw [hf]
  apply (div_eq_div_iff hd ht).mpr
  change A.eval (t^2) * r.denom.eval t = r.num.eval t * B.eval (t^2)
  rw [hA, hB, ← hc]
  ring

/-- Rational lifts through a square descend under injectivity. -/
theorem descend {f : Binary} (hi : Function.Injective (atPair f))
    {g h : RatFunc ℚ} (hc : ∀ᶠ t in (cofinite : Filter ℚ), ev t g = ev (t^2) h)
    (hg : Lift f g) : Lift f h := by
  obtain ⟨u,v,huv⟩ := hg
  have he := pair_eval f u v
  rw [huv] at he
  have hn := (neg_injective (G := ℚ)).tendsto_cofinite
  have heven : ∀ᶠ t in (cofinite : Filter ℚ), (ev t u,ev t v) = (ev (-t) u,ev (-t) v) := by
    filter_upwards [he, hc, hn.eventually he, hn.eventually hc] with t e c e' c'
    apply hi
    rw [← e, ← e', c, c', neg_sq]
  obtain ⟨u',hu⟩ := descend_even u (heven.mono fun _ eq => congrArg Prod.fst eq)
  obtain ⟨v',hv⟩ := descend_even v (heven.mono fun _ eq => congrArg Prod.snd eq)
  refine ⟨u', v', ev_ext sq_cofinite ?_⟩
  filter_upwards [sq_cofinite.eventually (pair_eval f u' v'), hu,hv,he,hc] with t e a b d c
  rw [e,a,b,← d,c]

/-- A power substitution with two freely chosen finite branch values. -/
def cover (a b : ℚ) (n : ℕ) : RatFunc ℚ :=
  fraction (C a + C b * X ^ n) (1 + X ^ n)

theorem cover_eval (a b : ℚ) (n : ℕ) (hn : 0 < n) :
    ∀ᶠ t in (cofinite : Filter ℚ), ev t (cover a b n) = (a + b * t^n) / (1 + t^n) := by
  have h : (1 + X ^ n : ℚ[X]) ≠ 0 := by
    intro he
    have h0 := congrArg (Polynomial.eval 0) he
    simp [zero_pow hn.ne'] at h0
  filter_upwards [eval_fraction (C a + C b * X ^ n) _ h] with t he
  simpa only [cover, eval_add, eval_mul, eval_C, eval_X, eval_pow, eval_one] using he

theorem cover_step (a b : ℚ) {n : ℕ} (hn : 0 < n) :
    ∀ᶠ t in (cofinite : Filter ℚ), ev t (cover a b (2*n)) = ev (t^2) (cover a b n) := by
  filter_upwards [cover_eval a b (2*n) (by omega), sq_cofinite.eventually
    (cover_eval a b n hn)] with t e e'
  rw [e, e', pow_mul]

/-- If a rational parameter has a right inverse outside a finite set, it
cannot lift to an injective pencil. Parametrize two parallel diagonals.
On either one, uniqueness determines the same difference of coordinates
as a rational function, even though the prescribed offsets differ. -/
theorem no_lift_of_right_inverse {f : Binary} (hi : Function.Injective (atPair f))
    (g : RatFunc ℚ) (σ : ℚ → ℚ) (hs : ∀ᶠ z in cofinite, ev (σ z) g = z) :
    ¬ Lift f g := by
  rintro ⟨u, v, huv⟩
  have hσ : Tendsto σ cofinite cofinite := by
    have h : Tendsto (fun t => ev t g) (map σ cofinite) cofinite := by
      rw [tendsto_map'_iff]
      exact tendsto_id.congr' (hs.mono fun _ h => h.symm)
    exact h.le_comap.trans (comap_cofinite_le _)
  have agree := pair_eval f u v
  rw [huv] at agree
  have diagonal (c : ℚ) : v = u + RatFunc.C c := by
    let d (x : ℚ) := (x, x + c)
    let z := atPair f ∘ d
    have hz : Function.Injective z :=
      hi.comp (show Function.Injective d from Function.LeftInverse.injective
        (g := Prod.fst) (fun _ => rfl))
    have lim := hσ.comp hz.tendsto_cofinite
    apply ev_ext lim
    filter_upwards [lim.eventually agree, hz.tendsto_cofinite.eventually hs,
      lim.eventually (regular u), lim.eventually (regular (RatFunc.C c))]
      with x hp hx hu hc
    have pair : (ev (σ (z x)) u, ev (σ (z x)) v) = d x :=
      hi (hp.symm.trans hx)
    unfold ev
    rw [RatFunc.eval_add _ _ hu hc, RatFunc.eval_C]
    exact congrArg Prod.snd pair |>.trans
      (congrArg (fun y : ℚ => y + c) (congrArg Prod.fst pair)).symm
  have bad := (diagonal 0).symm.trans (diagonal 1)
  simp at bad

theorem no_linear_lift {f : Binary} (hi : Function.Injective (atPair f))
    {a b : ℚ} (hab : a ≠ b) : ¬ Lift f (cover a b 1) := by
  let σ (z : ℚ) := (z - a) / (b - z)
  have right : ∀ᶠ z in (cofinite : Filter ℚ), (a + b * σ z) / (1 + σ z) = z := by
    filter_upwards [(Set.finite_singleton b).compl_mem_cofinite] with z h
    have h₁ : b - z ≠ 0 := sub_ne_zero.mpr (Ne.symm (show z ≠ b from h))
    have h₂ : 1 + σ z ≠ 0 := by
      intro he
      unfold σ at he
      field_simp at he
      exact hab (by linarith)
    apply (div_eq_iff h₂).mpr
    unfold σ
    field_simp
    ring
  have hm : Tendsto (fun t => (a + b * t) / (1 + t)) (map σ cofinite) cofinite := by
    rw [tendsto_map'_iff]
    exact tendsto_id.congr' (right.mono fun _ h => h.symm)
  have hσ : Tendsto σ cofinite cofinite := hm.le_comap.trans (comap_cofinite_le _)
  apply no_lift_of_right_inverse hi _ σ
  filter_upwards [right, hσ.eventually (cover_eval a b 1 (by decide))] with z hz hv
  simpa only [pow_one, hz] using hv

theorem no_dyadic_lift {f : Binary} (hi : Function.Injective (atPair f))
    {a b : ℚ} (hab : a ≠ b) (k : ℕ) : ¬ Lift f (cover a b (2^k)) := by
  induction k with
  | zero => exact no_linear_lift hi hab
  | succ k ih =>
    rw [pow_succ']
    exact fun h => ih (descend hi (cover_step a b (pow_pos (by decide) k)) h)

theorem no_fourth_lift {f : Binary} (hi : Function.Injective (atPair f))
    {a b : ℚ} (hab : a ≠ b) : ¬ Lift f (cover a b 4) :=
  no_dyadic_lift hi hab 2

end MO21003
#print axioms MO21003.no_dyadic_lift
