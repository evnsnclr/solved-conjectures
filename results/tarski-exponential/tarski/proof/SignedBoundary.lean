import SignedFinite

/-! Choose a truncating sphere with coefficient-field radius and no
boundary points over the distinguished projection. Then cut away the
boundary over a closed interval with coefficient-field endpoints. -/
noncomputable section
namespace TarskiDC.Reg.Signed
open FirstOrder FirstOrder.Language OMA.TarskiH3 Filter MvPolynomial TarskiLift

variable {M K : Type} [L.Structure M] [L.Structure K]
    [Field M] [LinearOrder M] [IsOrderedRing M] [Field K] [LinearOrder K] [IsOrderedRing K]
    {f : M →+* K} {n : ℕ} {P : Fin n → Poly M n} {k : Fin n} {x : Fin n → K}

theorem choose_size (h : Pair f) (hb : ∀ i, ∃ b : M, |x i| ≤ f b)
    (hfin : (fiber (curve f E P k) k (x k)).Finite) :
    ∃ c : M, size x < f c ∧ ∀ y ∈ curve f E P k, size y = f c → y k ≠ x k := by
  choose b hb using hb
  have hs : size x ≤ f (size b) := by
    simp only [size,map_sum,map_pow]
    apply Finset.sum_le_sum
    intro i _
    exact sq_le_sq.mpr ((hb i).trans (le_abs_self _))
  have hf : (f ⁻¹' (size '' fiber (curve f E P k) k (x k))).Finite :=
    (hfin.image size).preimage h.mono.injective.injOn
  obtain ⟨b',hb'⟩ := hf.bddAbove
  obtain ⟨c,hc⟩ := exists_gt (max (size b) b')
  refine ⟨c,hs.trans_lt (h.mono (lt_of_le_of_lt (le_max_left _ _) hc)),?_⟩
  intro y hy he hy'
  exact (lt_of_le_of_lt (le_max_right _ _) hc).not_ge
    (hb' (show c ∈ f ⁻¹' (size '' fiber (curve f E P k) k (x k)) from ⟨y,⟨hy,hy'⟩,he⟩))

variable [TopologicalSpace K] [OrderTopology K]

theorem boundary_interval (h : Pair f) {S : Set (Fin n → K)} (hS : CompactData S)
    {q : K} (hw : Wide f q) (hb : ∃ b : M, |q| ≤ f b)
    (hd : ∀ y ∈ S, ∃ z, f ∘ z = y) (hn : ∀ y ∈ S, y k ≠ q) :
    ∃ l r : M, f l < q ∧ q < f r ∧ ∀ y ∈ S, y k ∉ Set.Icc (f l) (f r) := by
  obtain ⟨b,hb⟩ := hb
  obtain ⟨hs,hc,u,v,hbox⟩ := hS
  have hl : ∃ l : M, f l < q ∧ ∀ y ∈ S, y k ≤ q → y k < f l := by
    let A := S ∩ {y | y k ≤ q}
    by_cases hne : A.Nonempty
    · have hA : CompactData A :=
        ⟨hs.inter (Defs.le h.b (Defs.var k) (Defs.const q)),
          hc.inter (isClosed_le (continuous_apply k) continuous_const),u,v,fun y hy => hbox y hy.1⟩
      obtain ⟨y,hy,hm⟩ := max_coord k h.b h.dk hA hne
      have hlt : y k < q := lt_of_le_of_ne hy.2 (hn _ hy.1)
      obtain ⟨z,rfl⟩ := hd _ hy.1
      obtain ⟨l,hzl,hlq⟩ := hw.1 (z k) hlt
      exact ⟨l,hlq,fun y hy hle => (hm y ⟨hy,hle⟩).trans_lt hzl⟩
    · refine ⟨-b-1,?_,fun y hy hle => (hne ⟨y,hy,hle⟩).elim⟩
      rw [map_sub,map_neg,map_one]
      linarith [(abs_le.mp hb).1]
  have hr : ∃ r : M, q < f r ∧ ∀ y ∈ S, q ≤ y k → f r < y k := by
    let A := S ∩ {y | q ≤ y k}
    by_cases hne : A.Nonempty
    · have hA : CompactData A :=
        ⟨hs.inter (Defs.le h.b (Defs.const q) (Defs.var k)),
          hc.inter (isClosed_le continuous_const (continuous_apply k)),u,v,fun y hy => hbox y hy.1⟩
      obtain ⟨y,hy,hm⟩ := min_coord k h.b h.dk hA hne
      have hlt : q < y k := lt_of_le_of_ne hy.2 (hn _ hy.1).symm
      obtain ⟨z,rfl⟩ := hd _ hy.1
      obtain ⟨r,hqr,hrz⟩ := hw.2 (z k) hlt
      exact ⟨r,hqr,fun y hy hle => hrz.trans_le (hm y ⟨hy,hle⟩)⟩
    · refine ⟨b+1,?_,fun y hy hle => (hne ⟨y,hy,hle⟩).elim⟩
      rw [map_add,map_one]
      linarith [(abs_le.mp hb).2]
  obtain ⟨l,hl,hl'⟩ := hl
  obtain ⟨r,hr,hr'⟩ := hr
  refine ⟨l,r,hl,hr,fun y hy hi => ?_⟩
  rcases le_total (y k) q with hle|hle
  · exact (hl' y hy hle).not_ge hi.1
  · exact (hr' y hy hle).not_ge hi.2

theorem truncate (h : Pair f) {l : ℕ} (ih : Below l) {s : Fin n → Bool} (hs : slots s < l)
    (hP : ∀ i, Clean s (P i)) (hk : P k = X (.inl k))
    (hr : ∀ x ∈ curve f E P k, (jac f E P x).det ≠ 0)
    (hw : Wide f (x k)) (hb : ∀ i, ∃ b : M, |x i| ≤ f b) :
    ∃ c u v : M, size x < f c ∧ f u < x k ∧ x k < f v ∧
      ∀ t ∈ Set.Icc (f u) (f v), ∀ y ∈ fiber (trunc f E P k (f c)) k t, size y < f c := by
  obtain ⟨c,hc,hn⟩ := choose_size h hb (finite_fiber h ih hs hP hk hr (x k))
  let S := {y | y ∈ curve f E P k ∧ size y = f c}
  have hS : CompactData S :=
    ⟨(curve_def f P k h.b).inter (defeq_term h.b (size_term h.b) (Defs.const (f c))),
      (curve_closed f E P k (exp_cont h.laws)).inter (isClosed_eq size_cont continuous_const),
      fun _ => -(f c + 1), fun _ => f c + 1, fun y hy => size_box hy.2.le⟩
  have hd : ∀ y ∈ S, ∃ z, f ∘ z = y := fun y hy =>
    ih h s hs y (level_regular f P k h.b h.dk h.laws hP hk hr hy.1 hy.2)
  obtain ⟨u,v,hu,hv,hcut⟩ := boundary_interval h hS hw (hb k) hd (k := k)
    (fun y hy => hn y hy.1 hy.2)
  refine ⟨c,u,v,hc,hu,hv,?_⟩
  rintro t ht y ⟨⟨hy,hle⟩,rfl⟩
  exact lt_of_le_of_ne hle fun he => hcut _ ⟨hy,he⟩ ht

end TarskiDC.Reg.Signed
#print axioms TarskiDC.Reg.Signed.truncate
