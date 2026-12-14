import SignedGuards
import SignedShearJac

/-! From any regular root with at least one exponential slot obtain
a regular curve with one fewer slot, carrying every old coordinate.
The guarded point is a regular root with the original slot count,
and its restoring equation has positive orientation at every crossing.
This uses the two-guard variant of the projection argument in
Berarducci–Gallinaro 12.1–12.2, with a shear to fix the omitted column. -/
noncomputable section
namespace TarskiDC.Reg.Signed
open MvPolynomial TarskiLift
variable {M K : Type} [Field M] [Field K] [LinearOrder K] [IsOrderedRing K] {n : ℕ}

structure Projection (f : M →+* K) (d : K → K) (s : Fin n → Bool) (x : Fin n → K) where
  t : Fin (n+3) → Bool
  P : Fin (n+3) → Poly M (n+3)
  k : Fin (n+3)
  g : Poly M (n+3)
  y : Fin (n+3) → K
  ι : Fin n → Fin (n+3)
  fewer : slots t < slots s
  clean : ∀ i, Clean t (P i)
  coord : P k = X (.inl k)
  regular : ∀ z ∈ curve f d P k, (jac f d P z).det ≠ 0
  positive : ∀ z ∈ curve f d P k, ev f d g z = 0 → 0 < ev f d (D P k g) z
  mem : y ∈ curve f d P k
  zero : ev f d g y = 0
  lift : y ∘ ι = x
  active : ∃ u, slots u = slots s ∧ RegularOn f d u y

variable {f : M →+* K} {d : K → K} {s : Fin n → Bool} {x : Fin n → K}

theorem projection_exists (hs : 0 < slots s) (hx : RegularOn f d s x) :
    Nonempty (Projection f d s x) := by
  obtain ⟨j,hj⟩ := Finset.card_pos.mp hs
  have hj := (Finset.mem_filter.mp hj).2
  obtain ⟨P,hP,hz,hr⟩ := hx
  obtain ⟨c,hc⟩ := choose_shear f d j P hr
  let Q := freed j c P
  let q := shear j c (detPoly P)
  let y := shearVec f d j c x
  let v := guardedVec f d Q q y
  let k := Fin.last n
  let g := restore j c
  have hQ : Q k = X (.inl k) := by simp [Q,k,freed]
  have hq : ev f d q y ≠ 0 := by
    rw [show q = shear j c (detPoly P) from rfl,ev_shear _ _ _ _ (shearVec_zero f d j c x),
      shearVec,baseVec_append,ev_detPoly]
    exact hr
  have hy : y ∈ curve f d Q k := freed_curve f d j c P hz
  have hv : v ∈ curve f d (guarded Q q) (twice k) := guarded_curve f d Q k q hy hq hc
  have hg : ev f d (raise (raise g)) v = 0 := by
    rw [show v = guardedVec f d Q q y from rfl,ev_guardedVec]
    exact shearVec_zero f d j c x
  have hp : ∀ z ∈ curve f d (guarded Q q) (twice k), ev f d (raise (raise g)) z = 0 →
      0 < ev f d (D (guarded Q q) (twice k) (raise (raise g))) z :=
    guarded_restored f d Q k q g (fun _ h => det_restore f d j c P h)
  let s' := append (off s j) false
  refine ⟨⟨append (append s' false) false,guarded Q q,twice k,raise (raise g),v,
    fun i => twice i.castSucc,?_,?_,guarded_coord _ _ _ hQ,guarded_regular f d Q k q,hp,
    hv,hg,?_,?_⟩⟩
  · simp only [s',slots_append]
    exact slots_off s j hj
  · exact guarded_clean Q q (freed_clean j c P hj hP) (clean_shear j c s hj (clean_det s hP))
  · funext i
    simp [v,y,shearVec]
  · let u := append s false
    have hQ' : ∀ i, Clean u (Q i) := freed_active j c P hj hP
    have hq' : Clean u q := active_shear j c s hj (clean_det s hP)
    have hg' : Clean u g := clean_restore j c s hj
    refine ⟨append (append u false) false,by simp [slots_append,u],?_⟩
    exact replace_regular f d _ _ (guarded_clean Q q hQ' hq') hv
      (clean_raise _ (clean_raise _ hg')) hg (hp v hv hg).ne'

theorem projected_curve (hs : 0 < slots s) (hx : RegularOn f d s x) :
    ∃ (t : Fin (n+3) → Bool) (P : Fin (n+3) → Poly M (n+3)) (k : Fin (n+3))
      (y : Fin (n+3) → K) (ι : Fin n → Fin (n+3)),
      slots t < slots s ∧ (∀ i, Clean t (P i)) ∧ P k = X (.inl k) ∧
      (∀ z ∈ curve f d P k, (jac f d P z).det ≠ 0) ∧ y ∈ curve f d P k ∧ y ∘ ι = x := by
  obtain ⟨p⟩ := projection_exists hs hx
  exact ⟨p.t,p.P,p.k,p.y,p.ι,p.fewer,p.clean,p.coord,p.regular,p.mem,p.lift⟩

end TarskiDC.Reg.Signed
#print axioms TarskiDC.Reg.Signed.projection_exists
#print axioms TarskiDC.Reg.Signed.projected_curve
