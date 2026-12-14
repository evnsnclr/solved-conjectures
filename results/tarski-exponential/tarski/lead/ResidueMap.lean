import TopLevel

/-! Residue representatives in a coefficient field of the top level.
The projection also controls the original finer valuation. -/
noncomputable section
namespace TarskiDC.Level
variable {K C : Type} [Field K] [Field C] [Algebra C K]
    {V W : ValuationSubring K}

theorem Base.le_one (h : Base C W.valuation) (c : C) :
    W.valuation (algebraMap C K c) ≤ 1 := by
  by_cases hc : c = 0
  · simp [hc]
  · exact (h c hc).le

theorem Base.eq_of_close (h : Base C W.valuation) {x : K} {a b : C}
    (ha : W.valuation (x - algebraMap C K a) < 1)
    (hb : W.valuation (x - algebraMap C K b) < 1) : a = b := by
  by_contra hn
  have hs := W.valuation.map_sub_lt hb ha
  rw [sub_sub_sub_cancel_left,← map_sub,h _ (sub_ne_zero.mpr hn)] at hs
  exact lt_irrefl _ hs

def project (h : Coeff C W.valuation) : W →+* C := by
  choose r hr using fun x : W => h.2 x (W.valuation_le_one x)
  refine {
    toFun := r
    map_zero' := h.1.eq_of_close (hr 0) (by simp)
    map_one' := h.1.eq_of_close (hr 1) (by simp)
    map_add' := ?_
    map_mul' := ?_
  }
  rotate_left
  · intro a b
    apply h.1.eq_of_close (hr (a+b))
    rw [map_add]
    change W.valuation ((a : K) + (b : K) - _) < 1
    rw [add_sub_add_comm]
    exact W.valuation.map_add_lt (hr a) (hr b)
  · intro a b
    apply h.1.eq_of_close (hr (a*b))
    rw [map_mul]
    change W.valuation ((a : K) * (b : K) - _) < 1
    rw [show (a : K)*b - algebraMap C K (r a)*algebraMap C K (r b) =
        ((a : K) - algebraMap C K (r a)) * b +
          algebraMap C K (r a) * ((b : K) - algebraMap C K (r b)) by ring]
    apply W.valuation.map_add_lt
    · rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le (W.valuation_le_one b)) (hr a)
    · rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le (h.1.le_one _)) (hr b)

theorem project_close (h : Coeff C W.valuation) (x : W) :
    W.valuation ((x : K) - algebraMap C K (project h x)) < 1 :=
  (h.2 x (W.valuation_le_one x)).choose_spec

theorem project_zero_iff (h : Coeff C W.valuation) (x : W) :
    project h x = 0 ↔ W.valuation (x : K) < 1 := by
  have h' := project_close h x
  constructor
  · intro he
    simpa only [he,map_zero,sub_zero] using h'
  · intro hx
    exact h.1.eq_of_close h' (by simpa only [map_zero,sub_zero] using hx)

theorem project_le (h : Coeff C W.valuation) (hw : V ≤ W) (x : W) :
    V.valuation (algebraMap C K (project h x)) ≤ V.valuation (x : K) := by
  by_cases hx : W.valuation (x : K) < 1
  · rw [(project_zero_iff h x).mpr hx,map_zero,map_zero]
    exact zero_le
  · have hle := refine_lt hw ((project_close h x).trans_le (not_lt.mp hx))
    have h' := V.valuation.map_sub_le (le_refl (V.valuation (x : K))) hle.le
    rwa [sub_sub_cancel] at h'

theorem project_one (h : Coeff C W.valuation) (hw : V ≤ W) (x : W)
    (hx : V.valuation (x : K) = 1) :
    V.valuation (algebraMap C K (project h x)) = 1 := by
  have he := refine_small hw (project_close h x)
  have h' := V.valuation.map_sub_eq_of_lt_left (he.trans_eq hx.symm)
  rwa [sub_sub_cancel,hx] at h'

def includeConst (h : Coeff C W.valuation) : C →+* W :=
  { toFun := fun c => ⟨algebraMap C K c, W.mem_of_valuation_le_one _ (h.1.le_one c)⟩
    map_zero' := Subtype.ext (map_zero _)
    map_one' := Subtype.ext (map_one _)
    map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
    map_mul' := fun _ _ => Subtype.ext (map_mul _ _ _) }

@[simp] theorem project_const (h : Coeff C W.valuation) (c : C) :
    project h (includeConst h c) = c :=
  h.1.eq_of_close (project_close h _) (by
    change W.valuation (algebraMap C K c - algebraMap C K c) < 1
    simp)

end TarskiDC.Level
#print axioms TarskiDC.Level.project_one
