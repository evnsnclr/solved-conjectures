import SampleLift
import Mathlib.Order.Filter.FilterProduct
import Mathlib.RingTheory.Adjoin.Polynomial.Bivariate
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.FieldTheory.RatFunc.IntermediateField

/-!
# Density of inverse pairs under a rational change of parameter

We use the field of germs at the OpenAI Hilbert sampler. Since its parameter
is transcendental and the field it generates is relatively algebraically
closed, a single algebraic relation on the inverse pairs gives a rational lift.
-/

open Filter Polynomial IntermediateField OAI.NumberTheory.Transcendence.PeriodRelations.Hilbert

namespace MO21003
noncomputable section

namespace Sampler

abbrev Space (s : Sample ℚ[X]) := Germ s.filter ℚ
def tau (s : Sample ℚ[X]) : Space s := Germ.ofFun (parameter s)

theorem polynomial_eval (s : Sample ℚ[X]) (z : s.I → ℚ) (p : ℚ[X]) :
    aeval (Germ.ofFun z : Space s) p = Germ.ofFun (fun i => p.eval (z i)) := by
  let φ : ℚ[X] →+* Space s :=
    (Germ.coeRingHom s.filter).comp (RingHom.pi fun i => evalRingHom (z i))
  have he : (aeval (R := ℚ) (Germ.ofFun z : Space s)).toRingHom = φ := by
    apply Polynomial.ringHom_ext' (Subsingleton.elim _ _)
    change aeval (R := ℚ) (Germ.ofFun z : Space s) X =
      Germ.ofFun (fun i => eval (z i) X)
    simp
  exact RingHom.congr_fun he p

theorem binary_eval (s : Sample ℚ[X]) (x y : s.I → ℚ) (f : Binary) :
    MvPolynomial.aeval ![(Germ.ofFun x : Space s), Germ.ofFun y] f =
      Germ.ofFun (fun i => atPair f (x i, y i)) := by
  let φ : Binary →+* Space s :=
    (Germ.coeRingHom s.filter).comp (RingHom.pi fun i => MvPolynomial.eval ![x i, y i])
  have he : (MvPolynomial.aeval (R := ℚ)
      ![(Germ.ofFun x : Space s), Germ.ofFun y]).toRingHom = φ := by
    apply MvPolynomial.ringHom_ext' (Subsingleton.elim _ _)
    intro j
    change MvPolynomial.aeval (R := ℚ) ![(Germ.ofFun x : Space s), Germ.ofFun y]
      (MvPolynomial.X j) =
      Germ.ofFun (fun i => MvPolynomial.eval ![x i, y i] (MvPolynomial.X j))
    simp only [MvPolynomial.aeval_X, MvPolynomial.eval_X]
    fin_cases j <;> rfl
  exact RingHom.congr_fun he f

theorem germ_transcendental (s : Sample ℚ[X]) {z : s.I → ℚ}
    (h : Tendsto z s.filter cofinite) :
    Transcendental ℚ (Germ.ofFun z : Space s) := by
  rintro ⟨p, hp, he⟩
  rw [polynomial_eval s] at he
  have hzero : ∀ᶠ i in s.filter, p.eval (z i) = 0 :=
    (Germ.coe_eq (g := fun _ => (0 : ℚ))).mp he
  obtain ⟨i,hi,hn⟩ := (hzero.and (h.eventually (eventually_eval_ne_zero_cofinite hp))).exists
  exact hn hi

theorem tau_transcendental (s : Sample ℚ[X]) : Transcendental ℚ (tau s) :=
  germ_transcendental s (avoids_finite s)

def embed (s : Sample ℚ[X]) (g : RatFunc ℚ) : Space s :=
  Germ.ofFun (fun i => ev (parameter s i) g)

theorem embed_mem (s : Sample ℚ[X]) (g : RatFunc ℚ) : embed s g ∈ ℚ⟮tau s⟯ := by
  refine (mem_adjoin_simple_iff ℚ _).mpr ⟨g.num, g.denom, ?_⟩
  unfold tau
  rw [polynomial_eval s, polynomial_eval s]
  rfl

private theorem bivariate_eval (s : Sample ℚ[X]) (x : s.I → ℚ) (P : Polynomial ℚ[X]) :
    aeval (Germ.ofFun x : Space s)
      (Bivariate.Transcendental.algEquivAdjoin (tau_transcendental s) P) =
        Germ.ofFun (fun i => P.eval₂ (s.ev i) (x i)) := by
  let e := Bivariate.Transcendental.algEquivAdjoin (tau_transcendental s)
  let φ : Polynomial ℚ[X] →+* Space s :=
    (Germ.coeRingHom s.filter).comp (RingHom.pi fun i => eval₂RingHom (s.ev i) (x i))
  let ψ : Polynomial ℚ[X] →+* Space s :=
    (aeval (R := Algebra.adjoin ℚ {tau s}) (Germ.ofFun x : Space s)).toRingHom.comp e.toRingEquiv.toRingHom
  have he : ψ = φ := by
    apply Polynomial.ringHom_ext
    · intro a
      change aeval (Germ.ofFun x : Space s) (e (C a)) =
        Germ.ofFun (fun i => (C a).eval₂ (s.ev i) (x i))
      have hC : e (C a) = C (algEquivOfTranscendental ℚ (tau s) (tau_transcendental s) a) :=
        Polynomial.map_C (algEquivOfTranscendental ℚ (tau s) (tau_transcendental s)).toRingEquiv.toRingHom
      rw [hC, aeval_C]
      change (Algebra.adjoin ℚ {tau s}).val
        (aeval (⟨tau s, Algebra.self_mem_adjoin_singleton ℚ (tau s)⟩ :
          Algebra.adjoin ℚ {tau s}) a) = _
      rw [← aeval_algHom_apply]
      change aeval (tau s) a = _
      unfold tau
      rw [polynomial_eval s]
      apply congrArg (Germ.ofFun (l := s.filter))
      funext i
      rw [eval₂_C, ev_parameter]
      rfl
    · change aeval (Germ.ofFun x : Space s) (e X) =
        Germ.ofFun (fun i => X.eval₂ (s.ev i) (x i))
      have hX : e X = X := Polynomial.map_X _
      rw [hX, aeval_X]
      simp only [eval₂_X]
  exact RingHom.congr_fun he P

/-- Every element algebraic over the parameter is already rational in it. -/
theorem rational_of_algebraic (s : Sample ℚ[X]) (x : Space s)
    (h : IsAlgebraic ℚ⟮tau s⟯ x) : ∃ r : RatFunc ℚ, embed s r = x := by
  induction x using Germ.inductionOn with
  | h x =>
    obtain ⟨P, hp, he⟩ := IntermediateField.isAlgebraic_adjoin_iff.mp h
    let e := Bivariate.Transcendental.algEquivAdjoin (tau_transcendental s)
    obtain ⟨Q, rfl⟩ := e.surjective P
    have hQ : Q ≠ 0 := fun hz => hp (by rw [hz, map_zero])
    rw [bivariate_eval s x Q] at he
    have hz : ∀ᶠ i in s.filter, Q.eval₂ (s.ev i) (x i) = 0 :=
      (Germ.coe_eq (g := fun _ => (0 : ℚ))).mp he
    obtain ⟨r, hr⟩ := lift_sampled_coordinate s x Q hQ hz
    exact ⟨r, Germ.coe_eq.mpr hr⟩
/-- If a dependent pair has transcendental polynomial value, both coordinates
are algebraic over that value. -/
private theorem dependent_coordinate {K : Type} [Field K] [CharZero K]
    (z : Fin 2 → K) (f : Binary) (hn : ¬ AlgebraicIndependent ℚ z)
    (hval : Transcendental ℚ (MvPolynomial.aeval z f))
    (i : Fin 2) : IsAlgebraic (Algebra.adjoin ℚ {MvPolynomial.aeval z f}) (z i) := by
  by_cases h : IsAlgebraic ℚ (z i)
  · exact h.extendScalars (algebraMap ℚ _).injective
  have ht : Transcendental ℚ (z i) := h
  let A := Algebra.adjoin ℚ {z i}
  have hcoord (j : Fin 2) : IsAlgebraic A (z j) := by
    by_cases hji : j = i
    · subst j
      exact isAlgebraic_algebraMap (A := K) (⟨z i, Algebra.self_mem_adjoin_singleton ℚ (z i)⟩ : A)
    by_contra hna
    apply hn
    apply (AlgebraicIndependent.iff_transcendental_adjoin_image j).mpr
    have : Subsingleton {k : Fin 2 // k ≠ j} := ⟨fun a b => Subtype.ext (by omega)⟩
    refine ⟨(algebraicIndependent_singleton_iff (⟨i,Ne.symm hji⟩ : {k : Fin 2 // k ≠ j})).mpr ht, ?_⟩
    have he : ({j}ᶜ : Set (Fin 2)) = {i} := by
      ext k
      simp only [Set.mem_compl_iff,Set.mem_singleton_iff]
      omega
    rw [he, Set.image_singleton]
    exact hna
  have hall (p : Binary) : IsAlgebraic A (MvPolynomial.aeval z p) := by
    induction p using MvPolynomial.induction_on with
    | C a =>
      rw [MvPolynomial.aeval_C]
      exact (isAlgebraic_algebraMap (A := K) a).extendScalars (algebraMap ℚ A).injective
    | add p q hp hq => rw [map_add]; exact hp.add hq
    | mul_X p j hp => rw [map_mul, MvPolynomial.aeval_X]; exact hp.mul (hcoord j)
  exact IsAlgebraic.adjoin_singleton ht hval (hall f)

theorem independent_of_no_lift (s : Sample ℚ[X]) (f : Binary) (g : RatFunc ℚ)
    (hg : Transcendental ℚ (embed s g)) (hn : ¬ Lift f g)
    (z : Fin 2 → Space s) (hxy : MvPolynomial.aeval z f = embed s g) :
    AlgebraicIndependent ℚ z := by
  by_contra hdep
  have hc (i : Fin 2) : ∃ u : RatFunc ℚ, embed s u = z i := by
    have hz := dependent_coordinate z f hdep (hxy.symm ▸ hg) i
    rw [hxy] at hz
    apply rational_of_algebraic s
    exact hz.tower_top_of_subalgebra_le (B := (ℚ⟮tau s⟯).toSubalgebra)
      (Algebra.adjoin_singleton_le (embed_mem s g))
  obtain ⟨u,hu⟩ := hc 0
  obtain ⟨v,hv⟩ := hc 1
  have hz : z = ![embed s u, embed s v] := by
    funext i
    fin_cases i
    · exact hu.symm
    · exact hv.symm
  rw [hz] at hxy
  unfold embed at hxy
  rw [binary_eval] at hxy
  have hm : ∀ᶠ i in s.filter, atPair f (ev (parameter s i) u, ev (parameter s i) v) =
      ev (parameter s i) g := Germ.coe_eq.mp hxy
  apply hn
  refine ⟨u,v,eq_on_sample s ?_⟩
  filter_upwards [(avoids_finite s).eventually (pair_eval f u v), hm] with i hi hj
  exact hi.trans hj

theorem independent_inverse (s : Sample ℚ[X]) (f : Binary) (g : RatFunc ℚ)
    (hg : Tendsto (fun t => ev t g) cofinite cofinite) (hn : ¬ Lift f g)
    (x y : ℚ → ℚ) (hxy : ∀ᶠ t in cofinite, atPair f (x t, y t) = ev t g) :
    AlgebraicIndependent ℚ ![(Germ.ofFun (x ∘ parameter s) : Space s),
      Germ.ofFun (y ∘ parameter s)] := by
  have ht : Transcendental ℚ (embed s g) :=
    germ_transcendental s (hg.comp (avoids_finite s))
  refine independent_of_no_lift s f g ht hn _ ?_
  rw [binary_eval]
  exact Germ.coe_eq.mpr ((avoids_finite s).eventually hxy)

end Sampler

open Sampler

/-- For a nonconstant cover without a rational lift, even after ignoring
finitely many parameters every choice of inverse pairs is Zariski dense. -/
theorem inverse_dense (f : Binary) (g : RatFunc ℚ)
    (hg : Tendsto (fun t => ev t g) cofinite cofinite) (hn : ¬ Lift f g)
    (x y : ℚ → ℚ) (hxy : ∀ᶠ t in cofinite, atPair f (x t, y t) = ev t g)
    (H : Binary) (hH : ∀ᶠ t in cofinite, atPair H (x t, y t) = 0) : H = 0 := by
  obtain ⟨s⟩ : Nonempty (Sample ℚ[X]) := ⟨Univariate.sample⟩
  have hi := independent_inverse s f g hg hn x y hxy
  apply algebraicIndependent_iff.mp hi H
  rw [binary_eval]
  exact (Germ.coe_eq (g := fun _ => (0 : ℚ))).mpr ((avoids_finite s).eventually hH)

theorem cover_tendsto {a b : ℚ} (hab : a ≠ b) {n : ℕ} (hn : 0 < n) :
    Tendsto (fun t => ev t (cover a b n)) cofinite cofinite := by
  apply le_cofinite_iff_eventually_ne.mpr
  intro c
  rw [eventually_map]
  have hd : (1 + X ^ n : ℚ[X]) ≠ 0 := by
    intro he
    have h0 := congrArg (Polynomial.eval 0) he
    simp [zero_pow hn.ne'] at h0
  have hp : C a + C b * X ^ n - C c * (1 + X ^ n) ≠ 0 := by
    intro he
    have h0 := congrArg (Polynomial.eval 0) he
    have h1 := congrArg (Polynomial.eval 1) he
    simp [zero_pow hn.ne'] at h0 h1
    apply hab
    linarith
  filter_upwards [cover_eval a b n hn, eventually_eval_ne_zero_cofinite hd,
    eventually_eval_ne_zero_cofinite hp] with t he hd' hp'
  rw [he]
  intro h
  apply hp'
  simp only [eval_add, eval_mul, eval_sub, eval_C, eval_one, eval_X, eval_pow, sub_eq_zero]
  simp only [eval_add, eval_one, eval_X, eval_pow] at hd'
  exact (div_eq_iff hd').mp h

theorem inverse_dense_fourth {f : Binary} (hi : Function.Injective (atPair f))
    {a b : ℚ} (hab : a ≠ b) (x y : ℚ → ℚ)
    (hxy : ∀ᶠ t in (cofinite : Filter ℚ), atPair f (x t, y t) = (a + b*t^4) / (1+t^4))
    (H : Binary) (hH : ∀ᶠ t in cofinite, atPair H (x t, y t) = 0) : H = 0 := by
  refine inverse_dense f _ (cover_tendsto hab (by decide : 0 < 4))
    (no_fourth_lift hi hab) x y ?_ H hH
  filter_upwards [hxy, cover_eval a b 4 (by decide)] with t ht he
  exact ht.trans he.symm

/-- The identity parameter is its own right inverse. -/
theorem no_identity_lift {f : Binary} (hi : Function.Injective (atPair f)) :
    ¬ Lift f RatFunc.X :=
  no_lift_of_right_inverse hi _ id
    (Eventually.of_forall fun t => RatFunc.eval_X (RingHom.id ℚ) t)

private theorem transfer_closure {K L : Type} [Field K] [CharZero K] [Field L] [CharZero L]
    (φ : K →ₐ[ℚ] L) (a b : K) (h : IsAlgebraic ℚ⟮a⟯ b)
    (hclose : ∀ z : L, IsAlgebraic ℚ⟮φ a⟯ z → z ∈ ℚ⟮φ a⟯) :
    b ∈ ℚ⟮a⟯ := by
  let ψ := (ℚ⟮a⟯).equivMap φ
  have hx : IsAlgebraic ((ℚ⟮a⟯).map φ) (φ b) := h.ringHom_of_comp_eq ψ φ ψ.injective rfl
  have he : (ℚ⟮a⟯).map φ = ℚ⟮φ a⟯ := by rw [IntermediateField.adjoin_map, Set.image_singleton]
  rw [he] at hx
  have hb := hclose (φ b) hx
  rw [←he] at hb
  exact ((ℚ⟮a⟯).map_mem_map φ).mp hb

/-- At any nonconstant cover without a rational lift, surjectivity embeds the
full plane function field into the sample field over the selected parameter. -/
theorem inverse_embedding (s : Sample ℚ[X]) (f : Binary) (g : RatFunc ℚ)
    (hg : Tendsto (fun t => ev t g) cofinite cofinite) (hn : ¬ Lift f g)
    (hs : Function.Surjective (atPair f)) :
    ∃ φ : FractionRing Binary →ₐ[ℚ] Space s,
      φ (algebraMap Binary (FractionRing Binary) f) = embed s g := by
  choose p hp using hs
  let x (t : ℚ) := (p (ev t g)).1
  let y (t : ℚ) := (p (ev t g)).2
  have hxy : ∀ᶠ t in cofinite, atPair f (x t, y t) = ev t g :=
    Eventually.of_forall fun t => hp (ev t g)
  have hi := independent_inverse s f g hg hn x y hxy
  have h := algebraicIndependent_iff_injective_aeval.mp hi
  refine ⟨IsFractionRing.liftAlgHom h, ?_⟩
  rw [IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_algebraMap]
  change MvPolynomial.aeval ![(Germ.ofFun (x ∘ parameter s) : Space s),
    Germ.ofFun (y ∘ parameter s)] f = embed s g
  rw [binary_eval]
  exact Germ.coe_eq.mpr ((avoids_finite s).eventually hxy)

/-- For a polynomial bijection the subfield generated by the polynomial is
relatively algebraically closed in the rational function field of the plane. -/
theorem relatively_closed {f : Binary} (hf : Function.Bijective (atPair f))
    (w : FractionRing Binary)
    (h : IsAlgebraic ℚ⟮algebraMap Binary (FractionRing Binary) f⟯ w) :
    w ∈ ℚ⟮algebraMap Binary (FractionRing Binary) f⟯ := by
  obtain ⟨s⟩ : Nonempty (Sample ℚ[X]) := ⟨Univariate.sample⟩
  have he (t : ℚ) : ev t RatFunc.X = t := RatFunc.eval_X _ _
  have hX : Tendsto (fun t => ev t RatFunc.X) cofinite cofinite := by
    simp only [he]
    exact tendsto_id
  obtain ⟨φ, hφ⟩ := inverse_embedding s f RatFunc.X hX (no_identity_lift hf.1) hf.2
  have hτ : embed s RatFunc.X = tau s := by
    unfold embed tau
    simp only [he]
  apply transfer_closure φ _ _ h
  rw [hφ, hτ]
  intro z hz
  obtain ⟨r,rfl⟩ := rational_of_algebraic s z hz
  exact embed_mem s r

end
end MO21003

#print axioms MO21003.inverse_dense_fourth
#print axioms MO21003.relatively_closed
