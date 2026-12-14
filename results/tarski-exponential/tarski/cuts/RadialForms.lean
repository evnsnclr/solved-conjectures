import RadialPart
import RankReal
import SignedProjection

/-!
If an unbounded regular root projects from a lower-complexity regular
curve, bounded integral combinations of its coordinates have standard
parts. This discharges the additional hypothesis of the relative
transcendence degree exclusion.
-/
noncomputable section
namespace TarskiDC.Reg.Signed
open FirstOrder FirstOrder.Language OMA.TarskiH3 MvPolynomial TarskiLift TarskiDC.Rank

variable {M K : Type} [Field M] [Field K] {n m l : ℕ}

theorem linear_label (f : M →+* K) (d : K → K) (t : Fin m → Bool) (x : Fin n → K)
    (y : Fin m → K) (p : Fin n → Fin m) (hp : y ∘ p = x)
    {ι : Type} [Fintype ι] (b : ι → Fin n) (c : ι → ℤ) :
    ∃ g : Poly M m, Clean t g ∧ ev f d g y = lin (x ∘ b) c := by
  subst x
  refine ⟨∑ i, c i • X (.inl (p (b i))),?_,?_⟩
  · simp [Clean, map_sum]
  · change eval₂Hom f (graph d id y) _ = ∑ i, c i • y (p (b i))
    simp only [map_sum, map_zsmul]
    simp [graph]

variable [L.Structure M] [L.Structure K] [LinearOrder M] [IsOrderedRing M]
    [LinearOrder K] [IsOrderedRing K] {f : M →+* K}

theorem bounded_at (bound : Level.FiniteBound) : ∀ {l : ℕ}, 0 < l → Below l → BoundedAt l := by
  intro l hl ih M K _ _ _ _ _ _ _ _ f h n s x hs hx
  rcases Nat.eq_zero_or_pos (slots s) with hzero | hpos
  · obtain ⟨y,rfl⟩ := ih h s (hzero.trans_lt hl) x hx
    intro i
    refine ⟨|y i|, abs_le.mpr ⟨?_,h.mono.monotone (le_abs_self _)⟩⟩
    rw [← map_neg]
    exact h.mono.monotone (neg_abs_le _)
  obtain ⟨t,P,k,y,p,ht,hP,hk,hr,hy,hp⟩ := projected_curve hpos hx
  let : Algebra M K := f.toAlgebra
  obtain ⟨Q,hQ,hz,hreg⟩ := hx
  refine Rank.bounded_of_finite bound h.b h.model (show StrictMono (algebraMap M K) from h.mono)
    E h.exp s Q x hQ hz hreg ?_
  rintro ⟨i,hi⟩ ι _ b _ c hc
  have hinf (u : M) : f u < size y := by
    by_contra! hle
    apply hi
    refine ⟨u + 1,?_⟩
    change |x i| ≤ f (u + 1)
    rw [map_add,map_one,← hp]
    exact abs_le.mpr (size_box hle (p i))
  obtain ⟨g,hg,he⟩ := linear_label f E t x y p hp b c
  change HasPart f (lin (x ∘ b) c)
  rw [← he]
  exact projection_part h ih (ht.trans_le hs) hP hk hr hg hy hinf (by rw [he]; exact hc)

end TarskiDC.Reg.Signed
#print axioms TarskiDC.Reg.Signed.bounded_at
