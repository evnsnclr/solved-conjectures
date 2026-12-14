import Equations
import BoundedBack

/-! Transfer without directly comparing arbitrary nonstandard models.
In one comparison the smaller model is real. In the other the larger
model satisfies the true theory. -/
open FirstOrder FirstOrder.Language OMA.TarskiH3 TarskiExponentialFunctionProblem
namespace TarskiDC

theorem Copies.cancel {A B C : Type} [L.Structure A] [L.Structure B] [L.Structure C]
    {f : A ↪[L] B} {k : B ↪[L] C} (h : Copies (k.comp f)) : Copies f := by
  classical
  intro s
  have hi (x) (hx : x ∈ s) := Finset.mem_image_of_mem k hx
  obtain ⟨g,hg,hinj,hfun,hrel⟩ := h (s.image k)
  refine ⟨g ∘ k,fun x hx => hg x (hi _ hx),
    fun x hx y hy hxy => k.injective (hinj _ (hi _ hx) _ (hi _ hy) hxy),?_,?_⟩
  · intro n a v hv hval
    have hv' : Structure.funMap a (k ∘ v) ∈ s.image k := by
      rw [← k.map_fun]
      exact hi _ hval
    have hf := hfun n a (k ∘ v) (fun i => hi _ (hv i)) hv'
    rw [← k.map_fun] at hf
    exact hf
  · intro n a v hv
    exact (hrel n a (k ∘ v) (fun i => hi _ (hv i))).trans (k.map_rel a v)

def Above (T : L.Theory) (R : Type) [L.Structure R] (M : Type) [L.Structure M] : Prop :=
  (M ⊨ T) ∧ Nonempty (R ↪[L] M)

theorem above_closed (T : L.Theory) (R : Type) [L.Structure R] :
    RClosed (Above T R) := by
  rintro M N m ⟨hm,⟨f⟩⟩
  exact ⟨closed_models T M N hm, ⟨(rdiag M N).toEmbedding.comp f⟩⟩

def FromReal (T : L.Theory) (R : Type) [L.Structure R] : Prop :=
  ∀ (N : Type) [L.Structure N], (N ⊨ T) → ∀ f : R ↪[L] N, Copies f

def IntoReal (T : L.Theory) (R : Type) [L.Structure R] : Prop :=
  ∀ (M N : Type) [L.Structure M] [L.Structure N], Above T R M → (N ≅[L] R) →
    ∀ f : M ↪[L] N, Copies f

theorem two_pass {T : L.Theory} {R : Type} [L.Structure R]
    (out : FromReal T R) (ret : IntoReal T R) : Reflects (Above T R) := by
  rintro M N _ _ hm ⟨hn,⟨i⟩⟩ f
  obtain ⟨k,_⟩ := (out N hn i).back
  have hr : RUp R N ≅[L] R := elementarilyEquivalent_iff.mpr (rup_sent R N)
  exact (ret M (RUp R N) hm hr (k.comp f)).cancel

theorem above_equiv {T : L.Theory} {R : Type} [L.Structure R] (hR : R ⊨ T)
    (out : FromReal T R) (ret : IntoReal T R)
    {M : Type} [L.Structure M] (hM : M ⊨ T) (f : R ↪[L] M) : M ≅[L] R := by
  have h : Above T R R := ⟨hR,⟨Embedding.refl L R⟩⟩
  exact ((two_pass out ret).equiv (above_closed T R) h ⟨hM,⟨f⟩⟩ f).symm

/-- Over real coefficients the first obstruction is precisely the need
for some finite witness, even if the supplied witness is infinite. -/
def NoEscape : Prop :=
  ∀ (N : Type) [L.Structure N] [Field N] [LinearOrder N] [IsOrderedRing N],
    Agrees N → (N ⊨ dcTheory) → ∀ f : ℝ →+* N, StrictMono f →
    (∀ x, f (Real.exp x) = E (f x)) → BoundedRoots E f

theorem from_real (h : NoEscape) : FromReal dcTheory ℝ := by
  intro N n hn f
  obtain ⟨_,_,_,b,he⟩ := field_exists (Theory.model_union_iff.mp hn).1
  have a : Agrees ℝ := ⟨rfl,rfl,fun _ _ => rfl,fun _ => rfl,fun _ _ => rfl,fun _ _ => Iff.rfl⟩
  exact copies_of_polynomial a b ((dc_model_iff _).mp hn).2
    (fun u hu he' => (boundedBack_iff he hu he').mpr (h N b hn u hu he')) f

/-- The larger model satisfies the real theory. Parameters still range
over the entire smaller field. -/
def TrueBack (T : L.Theory) (R : Type) [L.Structure R] : Prop :=
  ∀ (M N : Type) [L.Structure M] [L.Structure N]
    [Field M] [LinearOrder M] [IsOrderedRing M] [Field N] [LinearOrder N] [IsOrderedRing N],
    Agrees M → Agrees N → Above T R M → (N ≅[L] R) →
    ∀ f : M →+* N, StrictMono f → (∀ x, f (E x) = E (f x)) → PolynomialBack E E f

theorem into_real {T : L.Theory} {R : Type} [L.Structure R] (hR : R ⊨ T)
    (d : OrderedDC T) (h : TrueBack T R) : IntoReal T R := by
  intro M N m n hm hn f
  have ht : N ⊨ T := (Theory.model_iff _).mpr fun φ hφ =>
    (hn.realize_sentence φ).mpr ((Theory.model_iff _).mp hR φ hφ)
  obtain ⟨_,_,_,a,_⟩ := d M hm.1
  obtain ⟨_,_,_,b,hd⟩ := d N ht
  exact copies_of_polynomial a b hd (h M N a b hm hn) f

theorem of_two_pass (sc : RealSchanuelConjecture) (out : NoEscape)
    (ret : TrueBack dcTheory ℝ) : (Language.orderedExpField.completeTheory ℝ).IsDecidable := by
  apply of_semantic sc
  intro h
  have : ℝ ⊨ dcTheory := dc_model_real
  have heq (M : Type) [L.Structure M] (hm : M ⊨ dcTheory) : M ≅[L] ℝ := by
    obtain ⟨N,_,_,_,_,hMN,_,_,_,⟨f⟩,_⟩ := embedded h M hm
    have hn : N ⊨ dcTheory := (Theory.model_iff _).mpr fun φ hφ =>
      (hMN.realize_sentence φ).mp ((Theory.model_iff _).mp hm φ hφ)
    exact hMN.trans (above_equiv dc_model_real (from_real out)
      (into_real dc_model_real full_ordered ret) hn f)
  exact Theory.IsComplete.isComplete_iff_models_elementarily_equivalent.mpr
    ⟨Theory.Model.isSatisfiable ℝ, fun M N => (heq M M.is_model).trans (heq N N.is_model).symm⟩

#print axioms of_two_pass
end TarskiDC
