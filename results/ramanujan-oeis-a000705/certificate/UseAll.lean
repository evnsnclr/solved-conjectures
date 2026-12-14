import Events

/-! This conjunction supplies all 19 entry points to a single-root checker.
It is outside the proof and reference modules. It adds no new hypothesis. -/

theorem ExtraReplay.allTargets :
    (type_of% @OMA.S_oeis_a000705.main) ∧
    (type_of% @OEIS705.one_isSHC) ∧
    (type_of% @OEIS705.two_isSHC) ∧
    (type_of% @OEIS705.member_iff) ∧
    (type_of% @OEIS705.has_maximum) ∧
    (type_of% @OEIS705.infinite) ∧
    (type_of% @OEIS705.consecutive) ∧
    (type_of% @OEIS705.first_factor) ∧
    (type_of% @OEIS705.a000705) ∧
    (type_of% @OEIS705.prefix_characterization) ∧
    (type_of% @OEIS705.same_exponent) ∧
    (type_of% @OEIS705.no_three) ∧
    (type_of% @OEIS705.all_iff_largest) ∧
    (type_of% @OEIS705.boundary_tie) ∧
    (type_of% @OEIS705.crossing_wins) ∧
    (type_of% @OEIS705.first_window_check) ∧
    (type_of% @OEIS705.parameter_windows) ∧
    (type_of% @OEIS705.valuation_visits) ∧
    (type_of% @OEIS705.threshold_order) :=
  ⟨@OMA.S_oeis_a000705.main,
   @OEIS705.one_isSHC,
   @OEIS705.two_isSHC,
   @OEIS705.member_iff,
   @OEIS705.has_maximum,
   @OEIS705.infinite,
   @OEIS705.consecutive,
   @OEIS705.first_factor,
   @OEIS705.a000705,
   @OEIS705.prefix_characterization,
   @OEIS705.same_exponent,
   @OEIS705.no_three,
   @OEIS705.all_iff_largest,
   @OEIS705.boundary_tie,
   @OEIS705.crossing_wins,
   @OEIS705.first_window_check,
   @OEIS705.parameter_windows,
   @OEIS705.valuation_visits,
   @OEIS705.threshold_order⟩

#print axioms ExtraReplay.allTargets
