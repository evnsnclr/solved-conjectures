import Search

/-! Craig's trick at the frozen Gödel numbering. Use the effective forward
encoder of ovolee37 to compute an enumeration, without needing to compute
an inverse map from the FC syntax to the internal representation. -/

open FirstOrder FirstOrder.Language Encodable OMA.TarskiH3

namespace TarskiDC

def mark (φ : L.Sentence) : L.Sentence :=
  ((⊥ : L.Sentence).imp ⊥).imp φ

def tag (n : ℕ) : ℕ :=
  Nat.pair 3 (Nat.pair 3 (Nat.pair 11 (Nat.pair 11 n + 1) + 1) + 1) + 1

theorem tag_enc (φ : L.Sentence) : encode (mark φ) = tag (encode φ) := by
  rw [sentence_encode_eq, sentence_encode_eq φ]
  change encode (3 :: 3 :: 11 :: 11 :: fListEnc 0 (fromBF φ)) = _
  simp only [encode_list_cons, encode_nat, tag]

theorem tag_strict (n : ℕ) : n < tag n := by
  have h (a b : ℕ) : b < Nat.pair a b + 1 := by have := pair_add_ge a b; omega
  exact lt_trans (h 11 _) (lt_trans (h 11 _) (lt_trans (h 3 _) (h 3 _)))

theorem tag_prim : Primrec tag :=
  primrec_pair_succ.comp (Primrec.const 3)
    (primrec_pair_succ.comp (Primrec.const 3)
      (primrec_pair_succ.comp (Primrec.const 11)
        (primrec_pair_succ.comp (Primrec.const 11) Primrec.id)))

theorem marks_code (i : ℕ) (φ : L.Sentence) :
    encode (mark^[i] φ) = tag^[i] (encode φ) ∧ i ≤ encode (mark^[i] φ) := by
  induction i with
  | zero => exact ⟨rfl, Nat.zero_le _⟩
  | succ i ih =>
    rw [Function.iterate_succ_apply', tag_enc, Function.iterate_succ_apply']
    exact ⟨congrArg tag ih.1, Nat.succ_le_of_lt (lt_of_le_of_lt ih.2 (tag_strict _))⟩

theorem marks_realize (M : Type*) [L.Structure M] (i : ℕ) (φ : L.Sentence) :
    M ⊨ mark^[i] φ ↔ M ⊨ φ := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', mark, Sentence.realize_imp, Sentence.realize_imp]
    exact ⟨fun h => ih.mp (h id), fun h _ => ih.mpr h⟩

def padded (e : ℕ → Option ℕ) : L.Theory :=
  {ψ | ∃ i, ∃ φ : L.Sentence, e i = some (encode φ) ∧ mark^[i] φ = ψ}

def Presents (e : ℕ → Option ℕ) (T : L.Theory) : Prop :=
  (∀ i n, e i = some n → ∃ φ ∈ T, encode φ = n) ∧
  (∀ φ ∈ T, ∃ i, e i = some (encode φ))

theorem padded_equiv {e : ℕ → Option ℕ} {T : L.Theory} (he : Presents e T)
    (M : Type*) [L.Structure M] : M ⊨ padded e ↔ M ⊨ T := by
  rw [Theory.model_iff, Theory.model_iff]
  constructor
  · intro h φ hφ
    obtain ⟨i,hi⟩ := he.2 φ hφ
    exact (marks_realize M i φ).mp (h _ ⟨i, φ, hi, rfl⟩)
  · rintro h _ ⟨i, φ, hi, rfl⟩
    obtain ⟨ψ,hψ,heq⟩ := he.1 _ _ hi
    obtain rfl := encode_injective heq
    exact (marks_realize M i _).mpr (h _ hψ)

def PaddedCode (e : ℕ → Option ℕ) (n : ℕ) : Prop :=
  ∃ i < n+1, (e i).map (tag^[i]) = some n

theorem prim_padded {e : ℕ → Option ℕ} (he : Primrec e) : PrimrecPred (PaddedCode e) := by
  have hp : Primrec₂ fun i n : ℕ => (tag^[i]) n :=
    (Primrec.nat_iterate Primrec.fst Primrec.snd (tag_prim.comp Primrec.snd).to₂).to₂
  have hr : PrimrecRel fun i n : ℕ => (e i).map (tag^[i]) = some n :=
    (Primrec.eq.comp ((Primrec.option_map he hp).comp Primrec.fst)
      (Primrec.option_some.comp Primrec.snd)).primrecRel
  exact hr.exists_lt.comp Primrec.succ Primrec.id

theorem mem_padded {e : ℕ → Option ℕ} {T : L.Theory} (he : Presents e T)
    (ψ : L.Sentence) : PaddedCode e (encode ψ) ↔ ψ ∈ padded e := by
  constructor
  · rintro ⟨i, -, hi⟩
    cases h : e i with
    | none => simp [h] at hi
    | some n =>
      obtain ⟨φ, _, rfl⟩ := he.1 i n h
      refine ⟨i,φ,h,encode_injective ?_⟩
      rw [(marks_code i φ).1]
      simpa only [h, Option.map_some, Option.some.injEq] using hi
  · rintro ⟨i, φ, hi, rfl⟩
    exact ⟨i, Nat.lt_succ_of_le (marks_code i φ).2, by rw [hi, Option.map_some, (marks_code i φ).1]⟩

theorem finite_codes (B : L.Theory) (hb : B.Finite) :
    PrimrecPred fun n : ℕ => ∃ φ ∈ B, encode φ = n := by
  induction B, hb using Set.Finite.induction_on with
  | empty =>
    exact (Primrec.eq.comp (Primrec.const (0 : ℕ)) (Primrec.const 1)).of_eq fun _ => by simp
  | @insert a s _ _ ih =>
    exact ((Primrec.eq.comp (Primrec.const (encode a)) Primrec.id).or ih).of_eq fun n => by
      simp

theorem recursive_union {e : ℕ → Option ℕ} {T B : L.Theory}
    (hc : Primrec e) (he : Presents e T) (hb : B.Finite) : (B ∪ padded e : L.Theory).IsRecursive := by
  classical
  have hp := (finite_codes B hb).or (prim_padded hc)
  refine ⟨_, hp.decide.to_comp, fun ψ => ?_⟩
  simp only [decide_eq_true_eq, mem_padded he, Set.mem_union, encode_inj]
  simp

end TarskiDC
