import Scheme

/-! The scheme means definable completeness with arbitrary parameters. -/
open FirstOrder FirstOrder.Language OMA.TarskiH3

namespace TarskiDC

variable {M : Type*} [L.Structure M]

def extend {d : ℕ} (v : Fin d → M) (n : ℕ) : M :=
  if h : n < d then v ⟨n,h⟩ else zeroR M

theorem extend_snoc {d : ℕ} (v : Fin d → M) (x : M) :
    Function.update (extend v) d x = extend (Fin.snoc v x : Fin (d+1) → M) := by
  funext i
  by_cases h : i = d
  · subst i
    rw [Function.update_self, extend, dif_pos (by omega)]
    change x = (Fin.snoc v x : Fin (d+1) → M) (Fin.last d)
    rw [Fin.snoc_last]
  rw [Function.update_of_ne h]
  by_cases hi : i < d
  · rw [extend, extend, dif_pos hi, dif_pos (by omega)]
    change _ = (Fin.snoc v x : Fin (d+1) → M) (Fin.castSucc ⟨i,hi⟩)
    rw [Fin.snoc_castSucc]
  · simp [extend, hi, show ¬i < d+1 by omega]

theorem extension_realize {d : ℕ} (p : OForm) (hp : p.isBounded d = true) (v : Fin d → M) :
    p.Realize M (fun _ => zeroR M) (extend v) ↔ (toBF p hp).Realize Empty.elim v := by
  have h := fromBF_realize (fun _ => zeroR M) (extend v) v
    (fun i => by simp [extend, i.isLt]) (toBF p hp)
  rwa [fromBF_toBF] at h

def zeros {d : ℕ} (v : Fin d → M) : Fin (d+2) → M :=
  Fin.snoc (Fin.snoc v (zeroR M)) (zeroR M)

theorem realize_ax (d : ℕ) (p : OForm) (hp : p.isBounded (d+3) = true) :
    M ⊨ ax d p hp ↔ ∀ v : Fin d → M,
      SupProperty (fun x => (toBF p hp).Realize Empty.elim (Fin.snoc (zeros v) x)) := by
  change (toBF (body d p) _).alls.Realize (default : Empty → M) ↔ _
  rw [show (default : Empty → M) = Empty.elim from Subsingleton.elim _ _,
      BoundedFormula.realize_alls]
  apply forall_congr'
  intro v
  rw [← extension_realize, realize_body]
  apply iff_of_eq
  apply congrArg SupProperty
  funext x
  unfold fiber zeros
  rw [extend_snoc, extend_snoc, extend_snoc]
  exact propext (extension_realize p hp _)

theorem lift_eq {d : ℕ} (v : Fin d → M) (x : M) (φ : L.BoundedFormula Empty (d+1)) :
    (φ.liftAt 2 d).Realize Empty.elim (Fin.snoc (zeros v) x) ↔
    φ.Realize Empty.elim (Fin.snoc v x) := by
  rw [BoundedFormula.realize_liftAt (Nat.le_succ _)]
  apply iff_of_eq
  apply congrArg (φ.Realize Empty.elim)
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [Function.comp_apply, Fin.val_last, lt_self_iff_false, ↓reduceIte]
    change (Fin.snoc (zeros v) x : Fin (d+3) → M) (Fin.last (d+2)) = _
    rw [Fin.snoc_last, Fin.snoc_last]
  · simp only [Function.comp_apply, Fin.val_castSucc, j.isLt, ↓reduceIte, Fin.snoc_castSucc]
    change (Fin.snoc (zeros v) x : Fin (d+3) → M) j.castSucc.castSucc.castSucc = _
    simp [zeros]

theorem scheme_iff (M : Type*) [L.Structure M] : M ⊨ scheme ↔ DC M := by
  rw [Theory.model_iff]
  constructor
  · intro h d φ v
    have hp := fromBF_isBounded (φ.liftAt 2 d)
    have ha := (realize_ax d _ hp).mp (h _ ⟨d,_,hp,rfl⟩) v
    rw [toBF_fromBF] at ha
    simpa only [lift_eq] using ha
  · rintro h _ ⟨d,p,hp,rfl⟩
    exact (realize_ax d p hp).mpr fun v => h (d+2) (toBF p hp) (zeros v)

theorem dc_real : DC ℝ := by
  intro d φ v
  let S := {x : ℝ | φ.Realize Empty.elim (Fin.snoc v x)}
  intro hn hb
  have h : IsLUB S (sSup S) := isLUB_csSup hn hb
  exact ⟨sSup S, fun _ => ⟨fun _ hx => h.1 hx, fun hz => h.2 (fun _ hx => hz _ hx)⟩⟩

end TarskiDC
