import Root
import Fields

/-! A total primitive recursive generator for existential zero tests on
closed unit boxes. The term grammar and its scope checker are those of
ovolee37's OMA.TarskiH3. Malformed inputs select the zero-dimensional
test for the zero term. -/

open FirstOrder FirstOrder.Language Encodable OMA.TarskiH3
namespace TarskiDC

namespace BoxSyntax

def guardAt (i : ℕ) : OForm :=
  both (.le (.neg .one) (.bvar i)) (.le (.bvar i) .one)

def guards : ℕ → OForm
  | 0 => .eq .zero .zero
  | i+1 => both (guards i) (guardAt i)

theorem guards_bound (d i : ℕ) (hi : i ≤ d) : (guards i).isBounded d = true := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have hh : i < d := hi
    simp [guards, guardAt, both, OForm.isBounded, OTerm.isBounded, ih hh.le, hh]

def matrix (d : ℕ) (t : OTerm) := both (guards d) (.eq t .zero)

theorem matrix_bound (d : ℕ) (t : OTerm) (h : t.isBounded d = true) :
    (matrix d t).isBounded d = true := by
  simp [matrix, both, OForm.isBounded, OTerm.isBounded, h, guards_bound d d le_rfl]

def exQuant : ℕ → OForm → OForm
  | 0, p => p
  | i+1, p => exQuant i (ex i p)

theorem from_exs {d : ℕ} (p : L.BoundedFormula Empty d) :
    fromBF p.exs = exQuant d (fromBF p) := by
  induction d with
  | zero => rfl
  | succ d ih => rw [BoundedFormula.exs, ih]; rfl

def guardAtC (i : ℕ) : ℕ :=
  bothC (mkLeCode (encT (.neg .one)) (varC i)) (mkLeCode (varC i) (encT .one))

def guardsC : ℕ → ℕ := Nat.rec (motive := fun _ => ℕ)
  (encF (.eq .zero .zero)) (fun i c => bothC c (guardAtC i))

theorem guards_enc (d : ℕ) : guardsC d = encF (guards d) := by
  induction d with
  | zero => rfl
  | succ i ih =>
    change bothC (guardsC i) (guardAtC i) = _
    rw [ih]
    rfl

theorem guardsC_prim : Primrec guardsC := by
  have h : Primrec guardAtC :=
    bothC_prim.comp (primrec_mkLeCode.comp (Primrec.const _) varC_prim)
      (primrec_mkLeCode.comp varC_prim (Primrec.const _))
  exact Primrec.nat_rec₁ _ (bothC_prim.comp Primrec.snd (h.comp Primrec.fst)).to₂

def matrixC (d c : ℕ) : ℕ := bothC (guardsC d) (mkEqCode c (encT .zero))

theorem matrix_enc (d : ℕ) (t : OTerm) : matrixC d (encT t) = encF (matrix d t) := by
  rw [matrixC, guards_enc]
  rfl

theorem matrixC_prim : Primrec₂ matrixC :=
  (bothC_prim.comp (guardsC_prim.comp Primrec.fst)
    (primrec_mkEqCode.comp Primrec.snd (Primrec.const _))).to₂

def exStep (s : ℕ × ℕ) := (s.1 - 1, exC (s.1 - 1) s.2)
def exCloseC (d c : ℕ) := (exStep^[d] (d,c)).2

theorem exClose_enc (d : ℕ) (p : OForm) :
    exCloseC d (encF p) = encF (exQuant d p) := by
  induction d generalizing p with
  | zero => rfl
  | succ i ih =>
    unfold exCloseC
    rw [Function.iterate_succ_apply]
    exact ih (ex i p)

theorem exCloseC_prim : Primrec₂ exCloseC := by
  have h : Primrec exStep := (primrec_sub1.comp Primrec.fst).pair
    (exC_prim.comp (primrec_sub1.comp Primrec.fst) Primrec.snd)
  exact (Primrec.snd.comp (Primrec.nat_iterate Primrec.fst Primrec.id (h.comp Primrec.snd).to₂)).to₂

end BoxSyntax
open BoxSyntax

def boxSentence (d : ℕ) (t : OTerm) (h : t.isBounded d = true) : L.Sentence :=
  (toBF (matrix d t) (matrix_bound d t h)).exs

def boxCode (n : ℕ) : ℕ :=
  let fallback := encode (boxSentence 0 .zero rfl)
  let d := n.unpair.1
  let c := n.unpair.2
  if isBoundedTCode d c then (encodeIfBounded (exCloseC d (matrixC d c))).getD fallback
  else fallback

theorem boxCode_prim : Primrec boxCode := by
  have hd := primrec_unpair_fst
  have hc := primrec_unpair_snd
  have hf : Primrec fun _ : ℕ => encode (boxSentence 0 .zero rfl) := Primrec.const _
  exact primrec_ite_bool (primrec_isBoundedTCode.comp hd hc)
    (Primrec.option_getD.comp
      (primrec_encodeIfBounded.comp (exCloseC_prim.comp hd (matrixC_prim.comp hd hc))) hf) hf

theorem boxCode_correct (d : ℕ) (t : OTerm) (h : t.isBounded d = true) :
    boxCode (Nat.pair d (encT t)) = encode (boxSentence d t h) := by
  have hc : exCloseC d (matrixC d (encT t)) = encF (fromBF (boxSentence d t h)) := by
    rw [matrix_enc, exClose_enc, boxSentence, from_exs, fromBF_toBF]
  simp only [boxCode, Nat.unpair_pair, isBoundedTCode, decT_encT, h, ↓reduceIte, hc,
    encodeIfBounded_encF _ (fromBF_isBounded _), Option.getD_some, sentence_encode_eq]

theorem boxCode_total (n : ℕ) : ∃ (d : ℕ) (t : OTerm) (h : t.isBounded d = true),
    boxCode n = encode (boxSentence d t h) := by
  by_cases h : isBoundedTCode n.unpair.1 n.unpair.2 = true
  · cases ht : decT n.unpair.2 with
    | none => simp [isBoundedTCode, ht] at h
    | some t =>
      have hb : t.isBounded n.unpair.1 = true := by simpa [isBoundedTCode, ht] using h
      refine ⟨n.unpair.1,t,hb,?_⟩
      have hc := boxCode_correct n.unpair.1 t hb
      rwa [encT_decT ht, Nat.pair_unpair] at hc
  · exact ⟨0,.zero,rfl,by simp [boxCode, h]⟩

section
variable {K : Type*} [L.Structure K] [Field K] [LinearOrder K]

private theorem guard_realize (a : Agrees K) (i : ℕ) (v : ℕ → K) :
    (guardAt i).Realize K (fun _ => 0) v ↔ -1 ≤ v i ∧ v i ≤ 1 := by
  rw [guardAt, realize_both]
  change leR (Structure.funMap (L := L) fNeg ![oneR K]) (v i) ∧ leR (v i) (oneR K) ↔ _
  rw [a.neg, a.one, a.le, a.le]

private theorem guards_realize (a : Agrees K) (d : ℕ) (v : ℕ → K) :
    (guards d).Realize K (fun _ => 0) v ↔ ∀ i < d, -1 ≤ v i ∧ v i ≤ 1 := by
  induction d with
  | zero => simp [guards, OForm.Realize]
  | succ d ih =>
    rw [guards, realize_both, ih, guard_realize a]
    constructor
    · rintro ⟨h,h'⟩ i hi
      rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with rfl | hlt
      · exact h'
      · exact h i hlt
    · exact fun h => ⟨fun i hi => h i (Nat.lt_succ_of_lt hi), h d (Nat.lt_succ_self _)⟩

theorem box_realize [IsOrderedRing K] (a : Agrees K) (d : ℕ) (t : OTerm)
    (h : t.isBounded d = true) :
    K ⊨ boxSentence d t h ↔ ∃ v : ℕ → K,
      (∀ i < d, -1 ≤ v i ∧ v i ≤ 1) ∧ t.eval K (fun _ => 0) v = 0 := by
  let p := toBF (matrix d t) (matrix_bound d t h)
  have hreal (x : Fin d → K) (v : ℕ → K) (hv : ∀ i : Fin d, v i.val = x i) :
      p.Realize Empty.elim x ↔ (∀ i < d, -1 ≤ v i ∧ v i ≤ 1) ∧
        t.eval K (fun _ => 0) v = 0 := by
    rw [← fromBF_realize (fun _ => 0) v x hv, show fromBF p = matrix d t from fromBF_toBF _ _,
      matrix, realize_both, guards_realize a]
    change (_ ∧ t.eval K (fun _ => 0) v = zeroR K) ↔ _
    rw [a.zero]
  change p.exs.Realize (default : Empty → K) ↔ _
  rw [show (default : Empty → K) = Empty.elim from Subsingleton.elim _ _,
    BoundedFormula.realize_exs]
  constructor
  · rintro ⟨x,hx⟩
    exact ⟨extend x, (hreal x (extend x) (fun i => by simp [extend])).mp hx⟩
  · rintro ⟨v,hv⟩
    exact ⟨fun i => v i.val, (hreal _ v (fun _ => rfl)).mpr hv⟩

end

#print axioms TarskiDC.boxCode_prim
#print axioms TarskiDC.boxCode_correct
#print axioms TarskiDC.boxCode_total
#print axioms TarskiDC.box_realize
end TarskiDC
