import TaylorTransfer

/-! The two kernel and range decompositions at one valuation level. -/
noncomputable section
namespace TarskiDC.Level
variable {K C A T : Type} [Field K] [Field C] [Algebra C K]
    {V W : ValuationSubring K} [AddCommGroup A] [AddCommGroup T]

def Inputs.bounded (u : Inputs V.valuation A) (hw : V ≤ W) : A →ₗ[ℤ] W where
  toFun a := ⟨u.x a,hw (V.mem_of_valuation_le_one _ (u.small a).le)⟩
  map_add' _ _ := Subtype.ext (u.x.map_add _ _)
  map_smul' _ _ := Subtype.ext (u.x.map_smul _ _)

def Inputs.residue (u : Inputs V.valuation A) (hw : V ≤ W) (h : Coeff C W.valuation) :
    A →ₗ[ℤ] C := (project h).toAddMonoidHom.toIntLinearMap.comp (u.bounded hw)

def Inputs.high (u : Inputs V.valuation A) (hw : V ≤ W) (h : Coeff C W.valuation) :
    Inputs W.valuation (LinearMap.ker (u.residue hw h)) where
  x := u.x.comp (LinearMap.ker (u.residue hw h)).subtype
  inj := fun _ _ he => Subtype.ext (u.inj he)
  small a := (project_zero_iff h (u.bounded hw a.val)).mp a.property
  exp a := (u.exp a.val).imp fun _ hy => hy.coarsen hw

def Inputs.low (u : Inputs V.valuation A) (hw : V ≤ W) (h : Coeff C W.valuation) :
    Inputs (lower V C).valuation (LinearMap.range (u.residue hw h)) where
  x := (LinearMap.range (u.residue hw h)).subtype
  inj := Subtype.val_injective
  small a := by
    obtain ⟨b,hb⟩ := a.property
    change (lower V C).valuation a.val < 1
    rw [← hb]
    exact project_small h hw (u.bounded hw b) (u.small b)
  exp a := by
    obtain ⟨b,hb⟩ := a.property
    obtain ⟨y,hy⟩ := u.exp b
    let z : W := ⟨y, hw (V.mem_of_valuation_le_one _ hy.1.le)⟩
    refine ⟨project h z,?_⟩
    change Taylor _ a.val _
    rw [← hb]
    exact Taylor.descend h hw (x := u.bounded hw b) (y := z) hy

def Values.toUnits (u : Values V.valuation T) (W : ValuationSubring K) :
    AddChar (LinearMap.ker (valueMap W.valuation u.t)) W where
  toFun a := ⟨u.t a, W.mem_of_valuation_le_one _
    ((valueMap_eq_zero W.valuation u.t a).mp a.property).le⟩
  map_zero_eq_one' := Subtype.ext u.t.map_zero_eq_one
  map_add_eq_mul' a b := Subtype.ext (u.t.map_add_eq_mul a b)

def Values.low (u : Values V.valuation T) (hw : V ≤ W) (h : Coeff C W.valuation) :
    Values (lower V C).valuation (LinearMap.ker (valueMap W.valuation u.t)) where
  t := {
    toFun := fun a => project h (u.toUnits W a)
    map_zero_eq_one' := by rw [AddChar.map_zero_eq_one,map_one]
    map_add_eq_mul' := by intros; rw [AddChar.map_add_eq_mul,map_mul] }
  sep a ha := by
    let z := u.toUnits W a
    have he : V.valuation (algebraMap C K (project h z)) = 1 :=
      (lower_equiv (V := V) (C := C)).eq_one_iff_eq_one.mpr ha
    have hl := refine_small hw (project_close h z)
    have hv := V.valuation.map_add_eq_of_lt_right (hl.trans_eq he.symm)
    rw [sub_add_cancel,he] at hv
    exact Subtype.ext (u.sep a.val hv)

end TarskiDC.Level
#print axioms TarskiDC.Level.Inputs.low
#print axioms TarskiDC.Level.Values.low
