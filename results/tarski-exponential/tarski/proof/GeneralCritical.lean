import GeneralLinear

/-! Ratio criticality and local constancy, without differentiating division.
For numerator g and denominator h, the function g − c h has a derivative
linear in those of g and h. At the critical level c = g(0)/h(0), vanishing
of the Wronskian makes this difference a homogeneous linear solution. -/
noncomputable section
namespace TarskiDC.Reg
open FirstOrder FirstOrder.Language OMA.TarskiH3 Filter
open scoped Topology
variable {N : Type} [Field N] [LinearOrder N] [IsOrderedRing N]
  {g h : N → N} {x a b : N}

theorem Deriv.sub_mul (hg : Deriv g x a) (hh : Deriv h x b) (c : N) :
    Deriv (fun y => g y - c * h y) x (a-c*b) := by
  intro ε hε
  have he : 0 < ε/2 := half_pos hε
  have hp : 0 < |c| + 1 := by positivity
  obtain ⟨δ, hδ, hg⟩ := hg _ he
  obtain ⟨η, hη, hh⟩ := hh _ (div_pos he hp)
  refine ⟨min δ η, lt_min hδ hη, fun y hy => ?_⟩
  have h1 := hg y (lt_min_iff.mp hy).1
  have h2 := hh y (lt_min_iff.mp hy).2
  calc
    _ = |(g y - g x - a * (y - x)) - c * (h y - h x - b * (y - x))| := by congr 1; ring
    _ ≤ |g y - g x - a * (y - x)| + |c * (h y - h x - b * (y - x))| := abs_sub _ _
    _ ≤ ε / 2 * |y - x| + (|c|+1) * (ε / 2 / (|c|+1) * |y-x|) := by
      rw [abs_mul]
      exact add_le_add h1 (mul_le_mul (le_add_of_nonneg_right zero_le_one) h2
        (abs_nonneg _) hp.le)
    _ = ε * |y-x| := by field_simp; ring

variable [TopologicalSpace N] [OrderTopology N] [L.Structure N]

theorem unary_sub_mul (ha : Agrees N) (hg : Unary g) (hh : Unary h) (c : N) :
    Unary (fun t => g t - c * h t) := by
  let F (v : Fin 1 → N) : Fin 2 → N := ![g (v 0), h (v 0)]
  have hF : (Set.univ : Set N).DefinableMap L F := by
    intro i
    fin_cases i
    · exact hg
    · exact hh
  have hd : (Set.univ : Set N).DefinableFun L (fun v : Fin 2 → N => v 0 - c * v 1) :=
    Set.TermDefinable.definable_tupleGraph _ _
      (Defs.sub ha (Defs.var 0) (Defs.mul ha (Defs.const c) (Defs.var 1)))
  exact hd.comp hF

theorem ratio_critical (R : ScalarRules N) (hg : Deriv g 0 a) (hh : Deriv h 0 b)
    (hp : 0 < h 0) (hm : ∀ᶠ t in 𝓝 (0:N), g 0 / h 0 ≤ g t / h t) :
    a * h 0 - g 0 * b = 0 := by
  let c := g 0 / h 0
  have hc : c * h 0 = g 0 := div_mul_cancel₀ _ hp.ne'
  have hmin : IsLocalMin (fun t => g t - c * h t) 0 := by
    filter_upwards [hm, (R.cont hh).eventually (lt_mem_nhds hp)] with t ht ht'
    change g 0 - c * h 0 ≤ g t - c * h t
    rw [hc, sub_self]
    exact sub_nonneg.mpr ((le_div_iff₀ ht').mp ht)
  have he := R.min (hg.sub_mul hh c) hmin
  rw [sub_eq_zero.mp he, ← hc]
  ring

theorem ratio_flat (ha : Agrees N) (dc : DC N) (R : ScalarRules N)
    (hg : Unary g) (hh : Unary h) (a b : N → N)
    (hp : 0 < h 0) (hb : ContinuousAt b 0)
    (hd : ∀ᶠ t in 𝓝 (0:N), Deriv g t (a t) ∧ Deriv h t (b t))
    (hw : ∀ᶠ t in 𝓝 (0:N), a t * h t - g t * b t = 0) :
    ∀ᶠ t in 𝓝 (0:N), g t / h t = g 0 / h 0 := by
  let c := g 0 / h 0
  have hc : c * h 0 = g 0 := div_mul_cancel₀ _ hp.ne'
  have hk : ContinuousAt h 0 := R.cont hd.self_of_nhds.2
  have hpos : ∀ᶠ t in 𝓝 (0:N), 0 < h t := hk.eventually (lt_mem_nhds hp)
  let u := fun (_ : Fin 1) t => g t - c * h t
  let B := fun (_ _ : Fin 1) t => b t / h t
  have hu : ∀ᶠ t in 𝓝 (0:N), ∀ i, Deriv (u i) t (∑ j, B i j t * u j t) := by
    filter_upwards [hd, hw, hpos] with t ht ht' ht''
    intro i
    have he : (∑ j, B i j t * u j t) = a t - c * b t := by
      simp only [Fin.sum_univ_one, B, u]
      field_simp
      linear_combination -ht'
    rw [he]
    exact ht.1.sub_mul ht.2 c
  have hsol := linear_zero ha dc R u B (fun _ => unary_sub_mul ha hg hh c)
    (fun _ => sub_eq_zero.mpr hc.symm) (fun _ _ => hb.div hk hp.ne') hu
  filter_upwards [hsol, hpos] with t ht ht'
  exact (div_eq_iff ht'.ne').mpr (sub_eq_zero.mp (ht 0))

end TarskiDC.Reg
#print axioms TarskiDC.Reg.ratio_flat
#print axioms TarskiDC.Reg.ratio_critical
