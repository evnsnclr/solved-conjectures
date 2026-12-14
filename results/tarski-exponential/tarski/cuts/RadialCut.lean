import SignedPair

/-!
A cut test for a bounded value q in an ordered extension. Suppose the
smaller field defines a predicate on closed intervals with two properties.
Every interval strictly containing q passes the test, and every interval
passing it meets a fixed finite upper-field set. Finitely many endpoint
exceptions are allowed. If q lacked a standard part, a suitable fixed
right endpoint would make the lower cut of q definable.
-/
noncomputable section
namespace TarskiDC.Reg.Signed
open FirstOrder FirstOrder.Language OMA.TarskiH3
variable {M K : Type} [Field M] [LinearOrder M] [IsOrderedRing M]
    [Field K] [LinearOrder K] [IsOrderedRing K] {f : M →+* K} {q : K}

def HasPart (f : M →+* K) (q : K) : Prop :=
  ∃ a : M, ∀ d : M, 0 < d → |q - f a| < f d

theorem wide_of_no_part (hf : StrictMono f) (hn : ¬ HasPart f q) :
    Wide f q ∧ ∀ a, f a ≠ q := by
  have hdiff (a : M) : ∃ d : M, 0 < d ∧ f d ≤ |q - f a| := by
    by_contra! h
    exact hn ⟨a,h⟩
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro a ha
    obtain ⟨d,hd,hh⟩ := hdiff a
    refine ⟨a + d/2, hf (lt_add_of_pos_right _ (half_pos hd)), ?_⟩
    rw [map_add, add_comm, ← lt_sub_iff_add_lt]
    rw [abs_of_pos (sub_pos.mpr ha)] at hh
    exact (hf (half_lt_self hd)).trans_le hh
  · intro a ha
    obtain ⟨d,hd,hh⟩ := hdiff a
    refine ⟨a - d/2, ?_, hf (sub_lt_self _ (half_pos hd))⟩
    rw [map_sub]
    rw [abs_of_neg (sub_neg.mpr ha)] at hh
    linarith only [hh, hf (half_lt_self hd)]
  · intro a ha
    refine hn ⟨a,fun d hd => ?_⟩
    rw [ha, sub_self, abs_zero, ← map_zero f]
    exact hf hd

private theorem avoiding_interval (hf : StrictMono f) (hw : Wide f q)
    (hne : ∀ a, f a ≠ q) (hb : ∃ b, |q| ≤ f b) {A : Set M} {B : Set K}
    (hA : A.Finite) (hB : B.Finite) :
    ∃ l r : M, f l < q ∧ q < f r ∧
      (∀ a ∈ Set.Icc l r, a ∉ A) ∧
      ∀ y ∈ B, y ≤ f r → ∀ a, q < f a → y < f a := by
  obtain ⟨b,hb⟩ := hb
  let G := {a | a ∈ A ∧ f a < q}
  have hG : G.Finite := hA.subset fun _ ha => ha.1
  have low : ∃ l : M, f l < q ∧ ∀ a ∈ G, a < l := by
    by_cases h : G.Nonempty
    · obtain ⟨a,ha,hm⟩ := Set.exists_max_image G id hG h
      obtain ⟨l,hl,hq⟩ := hw.1 a ha.2
      exact ⟨l, hq, fun z hz => lt_of_le_of_lt (hm z hz) (hf.lt_iff_lt.mp hl)⟩
    · refine ⟨-b-1,?_,fun z hz => (h ⟨z,hz⟩).elim⟩
      rw [map_sub, map_neg, map_one]
      linarith only [(abs_le.mp hb).1]
  let D := B ∪ (f '' A)
  let H := {z | z ∈ D ∧ ∃ a : M, q < f a ∧ f a ≤ z}
  have hH : H.Finite := (hB.union (hA.image f)).subset fun _ hz => hz.1
  have high : ∃ r : M, q < f r ∧ ∀ z ∈ H, f r < z := by
    by_cases h : H.Nonempty
    · obtain ⟨y,hy,hm⟩ := Set.exists_min_image H id hH h
      obtain ⟨a,ha,hay⟩ := hy.2
      obtain ⟨r,hq,hr⟩ := hw.2 a ha
      exact ⟨r,hq, fun z hz => lt_of_lt_of_le (hr.trans_le hay) (hm z hz)⟩
    · refine ⟨b+1, ?_, fun z hz => (h ⟨z,hz⟩).elim⟩
      rw [map_add, map_one]
      exact (abs_le.mp hb).2.trans_lt (lt_add_of_pos_right _ one_pos)
  obtain ⟨l,hl,hlo⟩ := low
  obtain ⟨r,hr,hhi⟩ := high
  refine ⟨l,r,hl,hr,?_,?_⟩
  · intro a ha ha'
    rcases lt_or_gt_of_ne (hne a) with h|h
    · exact (hlo a ⟨ha',h⟩).not_ge ha.1
    · have hz : f a ∈ H := ⟨Or.inr ⟨a,ha',rfl⟩, a,h,le_rfl⟩
      exact (hhi _ hz).not_ge (hf.monotone ha.2)
  · intro y hy hyr a ha
    by_contra! h
    exact (hhi y ⟨Or.inl hy, a,ha,h⟩).not_ge hyr

theorem part_of_interval_test [L.Structure M] (a : Agrees M) (dc : DC M)
    (hf : StrictMono f) (hb : ∃ b, |q| ≤ f b)
    {A : Set M} {B : Set K} (hA : A.Finite) (hB : B.Finite)
    (C : M → M → Prop)
    (hd : ∀ y, (Set.univ : Set M).Definable₁ L {x | C x y})
    (hin : ∀ x ∉ A, ∀ y ∉ A, f x < q → q < f y → C x y)
    (hout : ∀ x ∉ A, ∀ y ∉ A, C x y → ∃ z ∈ B, z ∈ Set.Icc (f x) (f y)) :
    HasPart f q := by
  by_contra hn
  obtain ⟨hw, hne⟩ := wide_of_no_part hf hn
  obtain ⟨l,r,hl,hr,hnot,hup⟩ := avoiding_interval hf hw hne hb hA hB
  have hlr := (hf.lt_iff_lt.mp (hl.trans hr)).le
  have hl' := hnot l ⟨le_rfl,hlr⟩
  have hr' := hnot r ⟨hlr,le_rfl⟩
  let S := {x | x ∈ Set.Icc l r ∧ C x r}
  have hS : (Set.univ : Set M).Definable₁ L S :=
    Defs.conj (Defs.conj (Defs.le a (Defs.const l) (Defs.var (0 : Fin 1)))
      (Defs.le a (Defs.var (0 : Fin 1)) (Defs.const r))) (hd r)
  have hleft : l ∈ S := ⟨⟨le_rfl,hlr⟩,hin l hl' r hr' hl hr⟩
  obtain ⟨s,hs⟩ := definable_lub a dc hS ⟨l,hleft⟩ ⟨r,fun _ h => h.1.2⟩
  rcases lt_or_gt_of_ne (hne s) with h|h
  · obtain ⟨m,hm,hq⟩ := hw.1 s h
    have ht : m ∈ Set.Icc l r :=
      ⟨(hs.1 hleft).trans (hf.lt_iff_lt.mp hm).le,(hf.lt_iff_lt.mp (hq.trans hr)).le⟩
    exact (hf.lt_iff_lt.mp hm).not_ge (hs.1 ⟨ht,hin _ (hnot _ ht) r hr' hq hr⟩)
  · obtain ⟨m,hq,hm⟩ := hw.2 s h
    apply (hf.lt_iff_lt.mp hm).not_ge
    apply hs.2
    intro x hx
    obtain ⟨y,hy,hy'⟩ := hout x (hnot x hx.1) r hr' hx.2
    exact (hf.lt_iff_lt.mp (hy'.1.trans_lt (hup y hy hy'.2 m hq))).le

end TarskiDC.Reg.Signed
#print axioms TarskiDC.Reg.Signed.part_of_interval_test
