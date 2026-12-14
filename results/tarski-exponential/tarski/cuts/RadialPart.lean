import RadialFinite
import RadialShell
import RadialTest

/-! Standard parts of bounded polynomial projections of unbounded
points on lower-complexity regular curves. The finite section at the
given point's radius controls a family of definable interval tests. -/
noncomputable section
namespace TarskiDC.Reg.Signed
open FirstOrder FirstOrder.Language OMA.TarskiH3 MvPolynomial

variable {M K : Type} [L.Structure M] [L.Structure K]
    [Field M] [LinearOrder M] [IsOrderedRing M] [Field K] [LinearOrder K] [IsOrderedRing K]
    {f : M →+* K} {n l : ℕ}

theorem projection_part (h : Pair f) (ih : Below l) {s : Fin n → Bool} (hs : slots s < l)
    {P : Fin n → Poly M n} (hP : ∀ i, Clean s (P i)) {k : Fin n} (hk : P k = X (.inl k))
    (hr : ∀ x ∈ curve f E P k, (jac f E P x).det ≠ 0)
    {g : Poly M n} (hg : Clean s g) {y : Fin n → K} (hy : y ∈ curve f E P k)
    (hinf : ∀ b : M, f b < size y) (hb : ∃ b : M, |ev f E g y| ≤ f b) :
    HasPart f (ev f E g y) := by
  let : TopologicalSpace K := Preorder.topology _
  let : OrderTopology K := ⟨rfl⟩
  obtain ⟨A,b₀,hA,hcrit,hlevels⟩ := radial_bounds h ih hs hP hk hr hg
  let B := ev f E g '' {z | z ∈ curve f E P k ∧ size z = size y}
  have hB : B.Finite := (finite_level h ih hs hP hk hr (size y)).image _
  have safe (a : M) (ha : a ∉ A) (b : M) (hb : b ∉ A) (u : M) :
      ∃ c : M, u ≤ c ∧ ∀ z ∈ shell f P k g (f a) (f b) (f c) (size y),
        ev f E g z ∈ Set.Ioo (f a) (f b) ∧ ev f E (radial P k) z ≠ 0 := by
    obtain ⟨ca,hca⟩ := hlevels a ha
    obtain ⟨cb,hcb⟩ := hlevels b hb
    obtain ⟨c,hc⟩ := exists_gt (max (max u b₀) (max ca cb))
    obtain ⟨⟨hu,h₀⟩,ha',hb'⟩ := (max_lt_iff.trans (and_congr max_lt_iff max_lt_iff)).mp hc
    refine ⟨c,hu.le,fun z hz => ⟨⟨?_,?_⟩,?_⟩⟩
    · exact hz.2.1.1.lt_of_ne fun he =>
        (h.mono ha').not_ge (hz.2.2.1.trans (hca _ hz.1 he.symm))
    · exact hz.2.1.2.lt_of_ne fun he =>
        (h.mono hb').not_ge (hz.2.2.1.trans (hcb _ hz.1 he))
    · exact fun he => (h.mono h₀).not_ge (hz.2.2.1.trans (hcrit _ hz.1 he))
  apply part_of_interval_test h.a h.dm h.mono hb hA hB (passes P k g) (passes_def h.a P k g)
  · intro a ha b hb ha' hb' u
    obtain ⟨c,huc,hc⟩ := safe a ha b hb u
    have hne : (shell f P k g (f a) (f b) (f c) (size y)).Nonempty :=
      ⟨y,hy,⟨ha'.le,hb'.le⟩,(hinf c).le,le_rfl⟩
    obtain ⟨z,hz,hproj,hsize⟩ :=
      (reach_both f P k h.b h.dk h.laws hk hr g _ _ _ _ hc hne).1
    obtain ⟨x,rfl⟩ := ih h s hs z (level_regular f P k h.b h.dk h.laws hP hk hr hz hsize)
    rw [h.eval_vector] at hproj
    have he : size (f ∘ x) = f (size x) := by simp [size,map_sum]
    rw [he] at hsize
    exact ⟨x,(h.curve_vector P k x).mp hz,
      ⟨h.mono.le_iff_le.mp hproj.1,h.mono.le_iff_le.mp hproj.2⟩,
      huc.trans (h.mono.injective hsize).ge⟩
  · intro a ha b hb hp
    obtain ⟨c,_,hc⟩ := safe a ha b hb 0
    obtain ⟨x,hx,hproj,hsize⟩ := hp c
    have hne : (shell f P k g (f a) (f b) (f c) (size y)).Nonempty := by
      refine ⟨f ∘ x,(h.curve_vector P k x).mpr hx,?_,?_⟩
      · rw [h.eval_vector]
        exact ⟨h.mono.monotone hproj.1,h.mono.monotone hproj.2⟩
      · rw [show size (f ∘ x) = f (size x) by simp [size,map_sum] ]
        exact ⟨h.mono.monotone hsize,(hinf _).le⟩
    obtain ⟨z,hz,hproj,hsize⟩ :=
      (reach_both f P k h.b h.dk h.laws hk hr g _ _ _ _ hc hne).2
    exact ⟨_,⟨z,⟨hz,hsize⟩,rfl⟩,hproj⟩

end TarskiDC.Reg.Signed
#print axioms TarskiDC.Reg.Signed.projection_part
