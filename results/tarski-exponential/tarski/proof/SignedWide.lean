import SignedRecip

/-! Every regular root whose reciprocal extensions are also bounded
is separated from each smaller-field point which it does not equal. -/
noncomputable section
namespace TarskiDC.Reg.Signed
open FirstOrder FirstOrder.Language OMA.TarskiH3 MvPolynomial TarskiLift
variable {M K : Type} [L.Structure M] [L.Structure K]
    [Field M] [LinearOrder M] [IsOrderedRing M] [Field K] [LinearOrder K] [IsOrderedRing K]
    {f : M →+* K} {n l : ℕ} {s : Fin n → Bool} {x : Fin n → K}

theorem bounded_gap (h : Pair f) (b : BoundedAt l) (hs : slots s ≤ l)
    (hx : RegularOn f E s x) (p : Poly M n) (hc : Clean s p)
    (hp : 0 < ev f E p x) : ∃ y : M, 0 < f y ∧ f y < ev f E p x := by
  obtain ⟨z,hz⟩ := b h _ _ ((slots_append s).trans_le hs)
    (recip_regular f E p hx hc hp.ne') (Fin.last n)
  simp only [recipVec,append_last] at hz
  have hlt : (ev f E p x)⁻¹ < f (z+1) := by
    rw [map_add,map_one]
    exact lt_of_le_of_lt ((le_abs_self _).trans hz) (lt_add_one _)
  have hz' := (inv_pos.mpr hp).trans hlt
  refine ⟨(z+1)⁻¹,?_,?_⟩
  · rw [map_inv₀]; exact inv_pos.mpr hz'
  · rw [map_inv₀]
    exact (inv_lt_comm₀ hz' hp).mpr hlt

theorem bounded_wide (h : Pair f) (b : BoundedAt l) (hs : slots s ≤ l)
    (hx : RegularOn f E s x) (k : Fin n) : Wide f (x k) := by
  constructor
  · intro a ha
    have e : ev f E (X (.inl k) - C a) x = x k - f a := by simp [ev,graph]
    obtain ⟨y,hp,hy⟩ := bounded_gap h b hs hx (X (.inl k) - C a) (by simp [Clean])
      (by rw [e]; exact sub_pos.mpr ha)
    rw [e] at hy
    refine ⟨a+y,?_⟩
    rw [map_add]
    constructor <;> linarith
  · intro a ha
    have e : ev f E (C a - X (.inl k)) x = f a - x k := by simp [ev,graph]
    obtain ⟨y,hp,hy⟩ := bounded_gap h b hs hx (C a - X (.inl k)) (by simp [Clean])
      (by rw [e]; exact sub_pos.mpr ha)
    rw [e] at hy
    refine ⟨a-y,?_⟩
    rw [map_sub]
    constructor <;> linarith

end TarskiDC.Reg.Signed
#print axioms TarskiDC.Reg.Signed.bounded_wide
