import Coefficient

/-!
A finite transcendence degree extension has an Archimedean top valuation
layer, with a coefficient field in the algebraically closed case. Minimize
remaining transcendence degree over the allowed pairs of coarsening and
trivially valued algebraically closed subfield.
-/
noncomputable section
namespace TarskiDC.Level
open Cardinal IntermediateField
variable {K M : Type} [Field K] [Field M] [Algebra M K] {V W : ValuationSubring K}

theorem coarsen_le (h : V ≤ W) {x y : K} (hv : V.valuation x ≤ V.valuation y) :
    W.valuation x ≤ W.valuation y := by
  obtain ⟨a,ha⟩ := (V.valuation_le_iff _ _).mp hv
  exact (W.valuation_le_iff _ _).mpr ⟨⟨a,h a.property⟩,ha⟩

theorem coarsen_eq (h : V ≤ W) {x y : K} (hv : V.valuation x = V.valuation y) :
    W.valuation x = W.valuation y := le_antisymm (coarsen_le h hv.le) (coarsen_le h hv.ge)

theorem refine_lt (h : V ≤ W) {x y : K} (hw : W.valuation x < W.valuation y) :
    V.valuation x < V.valuation y := lt_of_not_ge fun hv => hw.not_ge (coarsen_le h hv)

theorem coarsen_one (h : V ≤ W) {x : K} (hv : V.valuation x = 1) : W.valuation x = 1 := by
  simpa only [map_one] using coarsen_eq (y := 1) (x := x) h (by simpa only [map_one] using hv)

theorem refine_small (h : V ≤ W) {x : K} (hw : W.valuation x < 1) : V.valuation x < 1 := by
  simpa only [map_one] using refine_lt (y := 1) (x := x) h (by simpa only [map_one] using hw)

theorem Base.coarsen (h : Base M V.valuation) (hw : V ≤ W) : Base M W.valuation :=
  fun x hx => coarsen_one hw (h x hx)

theorem nontrivial_scale (hv : V ≠ ⊤) : ∃ z, 1 < V.valuation z := by
  by_contra! h
  exact hv (top_unique fun x _ => V.mem_of_valuation_le_one _ (h x))

theorem grow_if_not_top (hv : ¬ TopLevel V.valuation) :
    ∃ W : ValuationSubring K, V ≤ W ∧ W ≠ ⊤ ∧
      ∃ z, 1 < V.valuation z ∧ W.valuation z = 1 := by
  unfold TopLevel at hv
  push Not at hv
  obtain ⟨z,w,hz,hw⟩ := hv
  let P := fun x : K => ∃ n : ℕ, V.valuation x ≤ V.valuation z ^ n
  have inc (x : K) (hx : x ∈ V) : P x :=
    ⟨0,by simpa only [pow_zero] using (V.valuation_le_one_iff x).mpr hx⟩
  let W : ValuationSubring K := {
    carrier := {x | P x}
    zero_mem' := inc 0 V.zero_mem
    one_mem' := inc 1 V.one_mem
    neg_mem' := by
      rintro x ⟨n,hn⟩
      exact ⟨n,(V.valuation.map_neg _).trans_le hn⟩
    add_mem' := by
      rintro x y ⟨m,hm⟩ ⟨n,hn⟩
      exact ⟨max m n,V.valuation.map_add_le
        (hm.trans (pow_le_pow_right₀ hz.le (le_max_left _ _)))
        (hn.trans (pow_le_pow_right₀ hz.le (le_max_right _ _)))⟩
    mul_mem' := by
      rintro x y ⟨m,hm⟩ ⟨n,hn⟩
      refine ⟨m+n,?_⟩
      rw [map_mul,pow_add]
      exact mul_le_mul hm hn zero_le zero_le
    mem_or_inv_mem' := fun x => (V.mem_or_inv_mem x).imp (inc x) (inc x⁻¹) }
  have hle : V ≤ W := fun x => inc x
  refine ⟨W,hle,?_,z,hz,?_⟩
  · intro he
    have hx : w ∈ W := he.symm ▸ ValuationSubring.mem_top w
    obtain ⟨n,hn⟩ := hx
    exact (pow_lt_pow_right₀ hz (Nat.lt_succ_self n)).not_ge ((hw (n+1)).trans hn)
  · have hne : z ≠ 0 := by rintro rfl; simp at hz
    apply le_antisymm
    · exact (W.valuation_le_one_iff z).mpr (show z ∈ W from ⟨1,by simp⟩)
    · rw [W.valuation.one_le_val_iff hne,W.valuation_le_one_iff]
      exact hle ((V.valuation_le_one_iff _).mp ((V.valuation.one_le_val_iff hne).mp hz.le))

theorem residue_exists_of_min [IsAlgClosed K] [IsAlgClosed M]
    (h : Base M V.valuation) (hf : Algebra.trdeg M K < ℵ₀)
    (hmin : ∀ (D : IntermediateField M K), IsAlgClosed D → Base D V.valuation →
      Algebra.trdeg M K ≤ Algebra.trdeg D K) : Coeff M V.valuation := by
  refine ⟨h,fun z hz => ?_⟩
  by_contra! hn
  have he (c : M) : V.valuation (z - algebraMap M K c) = 1 := by
    apply le_antisymm _ (hn c)
    apply V.valuation.map_sub_le hz
    by_cases hc : c = 0
    · simp [hc]
    · exact (h c hc).le
  obtain ⟨hb,ht⟩ := extend_base h he
  let D := algebraicClosure M⟮z⟯ K
  have hcl : IsAlgClosed D := IsAlgClosure.isAlgClosed M⟮z⟯
  have hd := hmin (D.restrictScalars M) hcl hb.algebraic
  exact (trdeg_drop hf ht).not_ge (hd.trans (trdeg_sub M⟮z⟯ D))

theorem top_coefficient [IsAlgClosed K] (hv : V ≠ ⊤) (h : Base M V.valuation)
    (hf : Algebra.trdeg M K < ℵ₀) :
    ∃ (W : ValuationSubring K) (C : IntermediateField M K), V ≤ W ∧ W ≠ ⊤ ∧
      IsAlgClosed C ∧ Coeff C W.valuation ∧ TopLevel W.valuation := by
  classical
  let S : Set (ValuationSubring K × IntermediateField M K) :=
    {p | V ≤ p.1 ∧ p.1 ≠ ⊤ ∧ IsAlgClosed p.2 ∧ Base p.2 p.1.valuation}
  have hs : S.Nonempty :=
    ⟨(V,algebraicClosure M K),le_rfl,hv,IsAlgClosure.isAlgClosed M,h.algebraic⟩
  let d := fun p : ValuationSubring K × IntermediateField M K => Algebra.trdeg p.2 K
  let p := Function.argminOn d S hs
  let W := p.1
  let C := p.2
  obtain ⟨hw,hw',hcl,hb⟩ : V ≤ W ∧ W ≠ ⊤ ∧ IsAlgClosed C ∧ Base C W.valuation :=
    Function.argminOn_mem d S hs
  have hfc : Algebra.trdeg C K < ℵ₀ := (trdeg_sub M C).trans_lt hf
  have full (U : ValuationSubring K) (hu : W ≤ U) (hne : U ≠ ⊤) : Coeff C U.valuation := by
    apply residue_exists_of_min (hb.coarsen hu) hfc
    intro D hD hbase
    exact Function.argminOn_le d S (a := (U,D.restrictScalars M)) ⟨hw.trans hu,hne,hD,hbase⟩
  refine ⟨W,C,hw,hw',hcl,full W le_rfl hw',?_⟩
  by_contra hn
  obtain ⟨U,hu,hne,z,hz,hzu⟩ := grow_if_not_top hn
  obtain ⟨c,hc⟩ := (full U hu hne).2 z hzu.le
  have hl := refine_small hu hc
  have hv' : W.valuation (algebraMap C K c) ≤ 1 := by
    by_cases h0 : c = 0
    · simp [h0]
    · exact (hb c h0).le
  exact hz.not_ge (by
    simpa only [sub_add_cancel] using W.valuation.map_add_le hl.le hv')

end TarskiDC.Level
#print axioms TarskiDC.Level.top_coefficient
