import SignedPair

/-! A fresh point of an infinite fiber in an ultrapower contradicts
descent for regular systems with the lower mask. A pointwise finite
fiber suffices here, so we make no uniformity assumption. -/
noncomputable section
namespace TarskiDC.Reg.Signed
open FirstOrder FirstOrder.Language OMA.TarskiH3 Filter MvPolynomial TarskiLift

variable {M K : Type} [Field M] [Field K] {n : ℕ}

theorem map_clean (f : M →+* K) (s : Fin n → Bool) {p : Poly M n} (hp : Clean s p) :
    Clean s (MvPolynomial.map f p) := by
  have h (q : Poly M n) : prune s (MvPolynomial.map f q) = MvPolynomial.map f (prune s q) := by
    induction q using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp [hp,hq]
    | mul_X p i hp =>
      cases i with
      | inl i => simp [hp]
      | inr i => cases h : s i <;> simp [hp,h]
  rw [Clean,h,show prune s p = p from hp]

theorem ev_map (f : M →+* K) (d : K → K) (p : Poly M n) (x : Fin n → K) :
    ev (RingHom.id K) d (MvPolynomial.map f p) x = ev f d p x := by
  simp [ev]

theorem jac_map (f : M →+* K) (d : K → K) (P : Fin n → Poly M n) (x : Fin n → K) :
    jac (RingHom.id K) d (fun i => MvPolynomial.map f (P i)) x = jac f d P x := by
  ext i j
  simp [jac,grad,pderiv_map,ev_map]

variable [L.Structure K] [LinearOrder K] [IsOrderedRing K]

theorem rep_iff (x y : ℕ → K) :
    rep x = rep y ↔ ∀ᶠ j in U.toFilter, x j = y j := by
  constructor
  · exact fun e => Quotient.exact e
  · exact fun e => Quotient.sound e

theorem rep_fun2 (p : L.Functions 2) (x y : ℕ → K) :
    Structure.funMap (L := L) p ![rep x, rep y] =
    rep (fun i => Structure.funMap (L := L) p ![x i,y i]) := by
  let v : Fin 2 → ℕ → K := ![x,y]
  have hl : (fun i => rep (v i)) = ![rep x, rep y] := by funext j; fin_cases j <;> rfl
  have hr (s : ℕ) : (fun i => v i s) = ![x s,y s] := by funext j; fin_cases j <;> rfl
  have h : Structure.funMap (L := L) p (fun i => rep (v i)) =
      rep (fun j => Structure.funMap (L := L) p (fun i => v i j)) :=
    Ultraproduct.funMap_cast (M := fun _ : ℕ => K) (u := U) p v
  simpa only [hl,hr] using h

section
variable [Field (Up K)] [LinearOrder (Up K)] [IsOrderedRing (Up K)]

theorem rep_add (a : Agrees K) (b : Agrees (Up K)) (x y : ℕ → K) :
    rep x + rep y = rep (fun i => x i + y i) := by
  simp only [← a.add,← b.add,plus,rep_fun2]

theorem rep_mul (a : Agrees K) (b : Agrees (Up K)) (x y : ℕ → K) :
    rep x * rep y = rep (fun i => x i * y i) := by
  simp only [← a.mul,← b.mul,times,rep_fun2]

theorem rep_eval (a : Agrees K) (b : Agrees (Up K)) (x : ℕ → Fin n → K) (p : Poly K n) :
    ev (diagonal a b) E p (fun i => rep (fun j => x j i)) =
      rep (fun j => ev (RingHom.id K) E p (x j)) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp only [ev,eval₂_C,RingHom.id_apply]; rfl
  | add p q hp hq =>
    unfold ev at *
    simp only [eval₂_add,hp,hq,rep_add a b]
  | mul_X p i hp =>
    unfold ev at *
    simp only [eval₂_mul,eval₂_X,hp]
    cases i <;> simp only [graph,Sum.elim_inl,Sum.elim_inr,id_eq,Function.comp_apply,
      rep_exp,rep_mul a b]

theorem no_fresh (a : Agrees K) (b : Agrees (Up K)) (x : ℕ → Fin n → K)
    (hi : Function.Injective x) : ¬∃ y, diagonal a b ∘ y = (fun i => rep (fun j => x j i)) := by
  rintro ⟨y,h⟩
  have ha : ∀ᶠ j in U.toFilter, ∀ i, y i = x j i :=
    eventually_all.mpr fun i => (rep_iff _ _).mp (congrFun h i)
  obtain ⟨j,hj⟩ := ha.exists
  obtain ⟨k,hk,hgt⟩ := (ha.and ((eventually_gt_atTop j).filter_mono Nat.hyperfilter_le_atTop)).exists
  exact hgt.ne (hi ((funext hj).symm.trans (funext hk)))

def roots (P : Fin n → Poly K n) : Set (Fin n → K) :=
  {x | (∀ i, ev (RingHom.id K) E (P i) x = 0) ∧ (jac (RingHom.id K) E P x).det ≠ 0}

theorem finite_of_diag (a : Agrees K) (b : Agrees (Up K)) {s : Fin n → Bool}
    (hd : Descends (diagonal a b) E s) (P : Fin n → Poly K n) (hP : ∀ i, Clean s (P i)) :
    (roots P).Finite := by
  by_contra hn
  haveI : Infinite ↥(roots P) := Set.infinite_coe_iff.mpr hn
  let X := Infinite.natEmbedding ↥(roots P)
  let x := fun j => (X j).val
  have hi : Function.Injective x := fun _ _ h => X.injective (Subtype.ext h)
  apply no_fresh a b x hi
  apply hd
  refine ⟨P,hP,?_,?_⟩
  · intro i
    rw [rep_eval,← map_zero (diagonal a b)]
    exact (rep_iff _ _).mpr (Eventually.of_forall fun j => (X j).property.1 i)
  · rw [← ev_detPoly,rep_eval,← map_zero (diagonal a b)]
    intro he
    obtain ⟨j,hj⟩ := ((rep_iff _ _).mp he).exists
    exact (X j).property.2 ((ev_detPoly _ _ _ _).symm.trans hj)

end

variable [L.Structure M] [LinearOrder M] [IsOrderedRing M] {f : M →+* K} {l : ℕ}

theorem finite_roots (h : Pair f) (ih : Below l) {s : Fin n → Bool} (hs : slots s < l)
    (P : Fin n → Poly K n) (hP : ∀ i, Clean s (P i)) :
    (roots P).Finite := by
  obtain ⟨g,p,j,a,_⟩ := field_exists (Theory.model_union_iff.mp h.up).1
  exact finite_of_diag h.b a (ih (h.diag a) s hs) P hP

theorem finite_fiber (h : Pair f) (ih : Below l) {s : Fin n → Bool} (hs : slots s < l)
    {P : Fin n → Poly M n} (hP : ∀ i, Clean s (P i)) {k : Fin n} (hk : P k = X (.inl k))
    (hr : ∀ x ∈ curve f E P k, (jac f E P x).det ≠ 0) (t : K) :
    (fiber (curve f E P k) k t).Finite := by
  let Q := fun i => MvPolynomial.map f (P i)
  have hQ (i) : Clean s (Q i) := map_clean f s (hP i)
  let g : Poly K n := X (.inl k) - C t
  have hg : Clean s g := by simp [Clean,g]
  apply (finite_roots h ih hs _ (clean_update s hQ k hg)).subset
  rintro x ⟨hx,ht⟩
  constructor
  · intro i
    by_cases hi : i = k
    · subst i
      simp [g,ev,graph,ht]
    · rw [Function.update_of_ne hi]
      exact (ev_map f E (P i) x).trans (hx i hi)
  · have heq : jac (RingHom.id K) E (Function.update Q k g) x =
        jac (RingHom.id K) E Q x := by
      ext i j
      by_cases hi : i = k
      · subst i; simp [jac,grad,hk,Q,g]
      · simp [jac,Function.update_of_ne hi]
    rw [heq,jac_map]
    exact hr x hx

end TarskiDC.Reg.Signed
#print axioms TarskiDC.Reg.Signed.finite_fiber
