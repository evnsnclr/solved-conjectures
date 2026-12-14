import SignedBoundary
import SignedBehavior

/-! Descend a bounded, cut-separated point of an oriented transversal
of a regular curve with a smaller mask. All fiber finiteness and
boundary hypotheses follow from the smaller-mask descent assumption. -/
noncomputable section
namespace TarskiDC.Reg.Signed
open FirstOrder FirstOrder.Language OMA.TarskiH3 Filter MvPolynomial TarskiLift

variable {M K : Type} [L.Structure M] [L.Structure K]
    [Field M] [LinearOrder M] [IsOrderedRing M] [Field K] [LinearOrder K] [IsOrderedRing K]
    {f : M →+* K} {n : ℕ} {P : Fin n → Poly M n} {k : Fin n} {x : Fin n → K}

theorem Pair.ev_comp (h : Pair f) (p : Poly M n) (y : Fin n → M) :
    ev f E p (f ∘ y) = f (ev (RingHom.id M) E p y) := by
  have hg : graph E id (f ∘ y) = f ∘ graph E id y := by
    funext i
    cases i with
    | inl i => rfl
    | inr i => exact (h.exp (y i)).symm
  rw [ev,hg,ev,eval₂_comp_right,MvPolynomial.map_id]

theorem Pair.trunc_iff (h : Pair f) (P : Fin n → Poly M n) (k : Fin n) (c : M) (y : Fin n → M) :
    y ∈ trunc (RingHom.id M) E P k c ↔ f ∘ y ∈ trunc f E P k (f c) := by
  have he : size (f ∘ y) = f (size y) := by simp [size]
  simp only [trunc,curve,Set.mem_setOf_eq,he,h.ev_comp,h.mono.le_iff_le,
    map_eq_zero_iff f f.injective]

theorem Pair.marker_iff (h : Pair f) (g J : Poly M n) (b : Bool) (y : Fin n → M) :
    y ∈ marker (ev (RingHom.id M) E g) (ev (RingHom.id M) E J) b ↔
    f ∘ y ∈ marker (ev f E g) (ev f E J) b := by
  have hp (x : M) : 0 < f x ↔ 0 < x := by simpa using h.mono.lt_iff_lt (a := 0) (b := x)
  have hn (x : M) : f x < 0 ↔ x < 0 := by simpa using h.mono.lt_iff_lt (a := x) (b := 0)
  have hq (x : M) : 0 ≤ f x ↔ 0 ≤ x := by simpa using h.mono.le_iff_le (a := 0) (b := x)
  cases b <;> simp only [marker,Set.mem_setOf_eq,h.ev_comp,hp,hn,hq]

theorem marked_def (b : Agrees K) (g : Poly M n) (c : K)
    (hf : ∀ t, (fiber (trunc f E P k c) k t).Finite) :
    CountDef K (marked f P k g c) :=
  count_def b (trunc_def f P k b c)
    (marker_def b (ev_term f b g id) (ev_term f b (detPoly P) id)) hf

theorem Pair.lower_finite (h : Pair f) {c : M}
    (hf : ∀ t, (fiber (trunc f E P k (f c)) k t).Finite) (u : M) :
    (fiber (trunc (RingHom.id M) E P k c) k u).Finite := by
  have hi : Function.Injective (fun y : Fin n → M => f ∘ y) :=
    fun _ _ hy => funext fun i => f.injective (congrFun hy i)
  apply ((hf (f u)).preimage hi.injOn).subset
  intro y hy
  exact ⟨(h.trunc_iff _ _ _ _).mp hy.1,congrArg f hy.2⟩

theorem descend_transversal (h : Pair f) {l : ℕ} (ih : Below l)
    {s : Fin n → Bool} (hs : slots s < l)
    (hP : ∀ i, Clean s (P i)) (hk : P k = X (.inl k))
    (hr : ∀ y ∈ curve f E P k, (jac f E P y).det ≠ 0)
    {g : Poly M n} (hpos : ∀ y ∈ curve f E P k, ev f E g y = 0 → 0 < ev f E (D P k g) y)
    (hx : x ∈ curve f E P k) (hg : ev f E g x = 0)
    (hw : Wide f (x k)) (hb : ∀ i, ∃ b : M, |x i| ≤ f b) :
    ∃ y, f ∘ y = x := by
  let : TopologicalSpace K := Preorder.topology K
  let : OrderTopology K := ⟨rfl⟩
  let : TopologicalSpace M := Preorder.topology M
  let : OrderTopology M := ⟨rfl⟩
  obtain ⟨c,u,v,hc,hu,hv,ht⟩ := truncate h ih hs hP hk hr hw hb
  have hd (y : Fin n → K) (hy : y ∈ curve f E P k) (t : M) (he : y k = f t) :
      ∃ z, f ∘ z = y :=
    ih h s hs y (slice_regular f E P k hP hk hy he (hr _ hy))
  have hfin (t : K) : (fiber (trunc f E P k (f c)) k t).Finite :=
    (finite_fiber h ih hs hP hk hr t).subset fun _ h => ⟨h.1.1,h.2⟩
  have hm := marked_def h.a g c (h.lower_finite hfin)
  have hn := marked_def h.b g (f c) hfin
  have he (t : M) : marked (RingHom.id M) P k g c t = marked f P k g (f c) (f t) :=
    count_eq f f.injective (h.trunc_iff P k c) (h.marker_iff g (detPoly P)) t
      (fun y hy => hd y hy.1.1 t hy.2)
  have hu' (t : K) (hi : t ∈ Set.Icc (f u) (f v)) :=
    behavior f P k g h.b h.dk h.laws hk hr hpos (hfin t) (ht t hi)
  have hj := (hu' (x k) ⟨hu.le,hv.le⟩).2 x ⟨⟨hx,hc.le⟩,rfl⟩ hg
  obtain ⟨t,heq⟩ := descend_jump h.a h.b h.dm h.dk f h.mono hm hn he hu hv hw
    (fun t hi => (hu' t hi).1) hj
  exact hd _ hx _ heq.symm

end TarskiDC.Reg.Signed
#print axioms TarskiDC.Reg.Signed.descend_transversal
