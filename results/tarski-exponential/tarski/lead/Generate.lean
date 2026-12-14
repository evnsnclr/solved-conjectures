import Craig
import Scheme

/-! A primitive recursive enumeration of exactly the unpadded supremum
sentences. For (d,c) we first check the syntax of c. Scope checking is
deferred until after constructing the whole sentence. -/

open FirstOrder FirstOrder.Language Encodable OMA.TarskiH3

namespace TarskiDC

def allC (k a : ℕ) := Nat.pair 4 (Nat.pair k a) + 1
def varC (k : ℕ) := Nat.pair 1 k + 1
def exC (k a : ℕ) := mkImpCode (allC k (mkImpCode a mkBotCode)) mkBotCode
def bothC (a b : ℕ) := mkImpCode (mkImpCode a (mkImpCode b mkBotCode)) mkBotCode

def mkBody (d c : ℕ) : ℕ :=
  let a := substBFCode (d+1, encT .zero) (substBFCode (d, encT .zero) c)
  let u := fun i => allC (d+2) (mkImpCode a (mkLeCode (varC (d+2)) (varC i)))
  mkImpCode (exC d (exC (d+1) (exC (d+2) a)))
    (mkImpCode (exC d (exC (d+1) (u d)))
      (exC d (allC (d+1) (bothC (u d)
        (mkImpCode (u (d+1)) (mkLeCode (varC d) (varC (d+1))))))))

theorem enc_sub (d : ℕ) (p : OForm) :
    substBFCode (d, encT .zero) (encF p) = encF (p.substB d .zero) := by
  simp only [substBFCode, decF_encF, decT_encT]

theorem enc_body (d : ℕ) (p : OForm) : mkBody d (encF p) = encF (body d p) := by
  unfold mkBody
  rw [enc_sub, enc_sub]
  rfl

theorem allC_prim : Primrec₂ allC :=
  (primrec_pair_succ.comp (Primrec.const 4) Primrec₂.natPair).to₂

theorem varC_prim : Primrec varC :=
  primrec_pair_succ.comp (Primrec.const 1) Primrec.id

theorem exC_prim : Primrec₂ exC :=
  (primrec_mkImpCode.comp
    (allC_prim.comp Primrec.fst (primrec_mkImpCode.comp Primrec.snd (Primrec.const mkBotCode)))
    (Primrec.const mkBotCode)).to₂

theorem bothC_prim : Primrec₂ bothC :=
  (primrec_mkImpCode.comp
    (primrec_mkImpCode.comp Primrec.fst (primrec_mkImpCode.comp Primrec.snd (Primrec.const mkBotCode)))
    (Primrec.const mkBotCode)).to₂

theorem mkBody_prim : Primrec₂ mkBody := by
  have hd : Primrec fun t : ℕ × ℕ => t.1 := Primrec.fst
  have h1 := Primrec.succ.comp hd
  have h2 := Primrec.succ.comp h1
  have hz : Primrec fun _ : ℕ × ℕ => encT .zero := Primrec.const _
  have ha := primrec_substBFCode.comp (h1.pair hz)
    (primrec_substBFCode.comp (hd.pair hz) Primrec.snd)
  have hu {f : ℕ × ℕ → ℕ} (hf : Primrec f) :=
    allC_prim.comp h2 (primrec_mkImpCode.comp ha
      (primrec_mkLeCode.comp (varC_prim.comp h2) (varC_prim.comp hf)))
  exact (primrec_mkImpCode.comp
    (exC_prim.comp hd (exC_prim.comp h1 (exC_prim.comp h2 ha)))
    (primrec_mkImpCode.comp (exC_prim.comp hd (exC_prim.comp h1 (hu hd)))
      (exC_prim.comp hd (allC_prim.comp h1 (bothC_prim.comp (hu hd)
        (primrec_mkImpCode.comp (hu h1)
          (primrec_mkLeCode.comp (varC_prim.comp hd) (varC_prim.comp h1)))))))).to₂

def quantify : ℕ → OForm → OForm
  | 0, p => p
  | n+1, p => quantify n (.all n p)

theorem quantify_bound (d : ℕ) (p : OForm) :
    (quantify d p).isBounded 0 = p.isBounded d := by
  induction d generalizing p with
  | zero => rfl
  | succ d ih => simp [quantify, ih, OForm.isBounded]

theorem from_alls {d : ℕ} (p : L.BoundedFormula Empty d) :
    fromBF p.alls = quantify d (fromBF p) := by
  induction d with
  | zero => rfl
  | succ d ih => rw [BoundedFormula.alls, ih]; rfl

def stepC (s : ℕ × ℕ) : ℕ × ℕ := (s.1 - 1, allC (s.1 - 1) s.2)
def closeC (d c : ℕ) : ℕ := (stepC^[d] (d,c)).2

theorem enc_close (d : ℕ) (p : OForm) : closeC d (encF p) = encF (quantify d p) := by
  induction d generalizing p with
  | zero => rfl
  | succ d ih =>
    unfold closeC
    rw [Function.iterate_succ_apply]
    exact ih (.all d p)

theorem closeC_prim : Primrec₂ closeC := by
  have h : Primrec stepC := (primrec_sub1.comp Primrec.fst).pair
    (allC_prim.comp (primrec_sub1.comp Primrec.fst) Primrec.snd)
  exact (Primrec.snd.comp (Primrec.nat_iterate Primrec.fst Primrec.id (h.comp Primrec.snd).to₂)).to₂

def generate (n : ℕ) : Option ℕ :=
  let d := n.unpair.1
  let c := n.unpair.2
  if isValidFCode c then encodeIfBounded (closeC d (mkBody d c)) else none

theorem generate_prim : Primrec generate :=
  primrec_ite_bool (primrec_isValidFCode.comp primrec_unpair_snd)
    (primrec_encodeIfBounded.comp (closeC_prim.comp primrec_unpair_fst
      (mkBody_prim.comp primrec_unpair_fst primrec_unpair_snd))) (Primrec.const none)

theorem generate_ax (d : ℕ) (p : OForm) (hp : p.isBounded (d+3) = true) :
    generate (Nat.pair d (encF p)) = some (encode (ax d p hp)) := by
  simp only [generate, Nat.unpair_pair, isValidFCode, decF_encF, Option.isSome_some, ↓reduceIte,
    enc_body, enc_close, sentence_encode_eq, ax, from_alls, fromBF_toBF]
  exact encodeIfBounded_encF _ (by rw [quantify_bound, body_bound, hp])

theorem present_scheme : Presents generate scheme := by
  constructor
  · intro i n h
    obtain ⟨d,c,rfl⟩ : ∃ d c, i = Nat.pair d c := ⟨_,_,(Nat.pair_unpair i).symm⟩
    cases hv : decF c with
    | none => simp [generate, isValidFCode, hv] at h
    | some p =>
      obtain rfl := encF_decF hv
      have h' := h
      simp only [generate, Nat.unpair_pair, isValidFCode, decF_encF, Option.isSome_some, ↓reduceIte,
        enc_body, enc_close] at h'
      obtain ⟨q,hq,hb,_⟩ := (encodeIfBounded_eq_some_iff _ _).mp h'
      rw [encF_injective hq, quantify_bound, body_bound] at hb
      exact ⟨ax d p hb, ⟨d,p,hb,rfl⟩, Option.some.inj ((generate_ax d p hb).symm.trans h)⟩
  · rintro _ ⟨d,p,hp,rfl⟩
    exact ⟨_, generate_ax d p hp⟩

def theory (B : L.Theory) : L.Theory := B ∪ padded generate

theorem recursive {B : L.Theory} (h : B.Finite) : (theory B).IsRecursive :=
  recursive_union generate_prim present_scheme h

end TarskiDC
