import Events
import SuiteReference

/-! Direct definitional equalities and application checks for the entire suite.
Every reference here comes from the independent Mathlib-only transcription.
The controls test definitional matching only. -/

example : (type_of% @OMA.S_oeis_a000705.main) = Transcription.OMA.S_oeis_a000705.expected := rfl
example : Transcription.OMA.S_oeis_a000705.expected := @OMA.S_oeis_a000705.main
example : (type_of% @ColossallyAbundantNumber.alaoglu_erdos_prime_powers_rational_conjecture) = Transcription.DeepReference.root := rfl
example : Transcription.DeepReference.root := @ColossallyAbundantNumber.alaoglu_erdos_prime_powers_rational_conjecture
example : (type_of% @OAI.NumberTheory.Transcendence.Exponential.four_exponentials_conjecture) = Transcription.DeepReference.four := rfl
example : Transcription.DeepReference.four := @OAI.NumberTheory.Transcendence.Exponential.four_exponentials_conjecture
example : (type_of% @OEIS705.member_iff) = Transcription.Expected.member := rfl
example : Transcription.Expected.member := @OEIS705.member_iff
example : (type_of% @OEIS705.consecutive) = Transcription.Expected.literal := rfl
example : Transcription.Expected.literal := @OEIS705.consecutive
example : (type_of% @OEIS705.infinite) = Transcription.Expected.infinite := rfl
example : Transcription.Expected.infinite := @OEIS705.infinite
example : (type_of% @OEIS705.first_factor) = Transcription.Expected.first := rfl
example : Transcription.Expected.first := @OEIS705.first_factor
example : (type_of% @OEIS705.a000705) = Transcription.Expected.product := rfl
example : Transcription.Expected.product := @OEIS705.a000705
example : (type_of% @OEIS705.prefix_characterization) = Transcription.Expected.prefixResult := rfl
example : Transcription.Expected.prefixResult := @OEIS705.prefix_characterization
example : (type_of% @OEIS705.all_iff_largest) = Transcription.Expected.historical := rfl
example : Transcription.Expected.historical := @OEIS705.all_iff_largest
example : (type_of% @OEIS705.boundary_tie) = Transcription.Expected.boundary := rfl
example : Transcription.Expected.boundary := @OEIS705.boundary_tie
example : (type_of% @OEIS705.first_window_check) = Transcription.Expected.initial := rfl
example : Transcription.Expected.initial := @OEIS705.first_window_check
example : (type_of% @OEIS705.parameter_windows) = Transcription.Expected.windows := rfl
example : Transcription.Expected.windows := @OEIS705.parameter_windows
example : (type_of% @OEIS705.valuation_visits) = Transcription.Expected.valuation := rfl
example : Transcription.Expected.valuation := @OEIS705.valuation_visits
example : (type_of% @OEIS705.threshold_order) = Transcription.Expected.enumeration := rfl
example : Transcription.Expected.enumeration := @OEIS705.threshold_order
example : (type_of% @OEIS705.one_isSHC) = Transcription.Expected.singleton := rfl
example : Transcription.Expected.singleton := @OEIS705.one_isSHC
example : (type_of% @OEIS705.two_isSHC) = Transcription.Expected.double := rfl
example : Transcription.Expected.double := @OEIS705.two_isSHC
example : (type_of% @OEIS705.has_maximum) = Transcription.Expected.attaining := rfl
example : Transcription.Expected.attaining := @OEIS705.has_maximum
example : (type_of% @OEIS705.same_exponent) = Transcription.Expected.joint := rfl
example : Transcription.Expected.joint := @OEIS705.same_exponent
example : (type_of% @OEIS705.no_three) = Transcription.Expected.atMostTwo := rfl
example : Transcription.Expected.atMostTwo := @OEIS705.no_three
example : (type_of% @OEIS705.crossing_wins) = Transcription.Expected.atCrossing := rfl
example : Transcription.Expected.atCrossing := @OEIS705.crossing_wins

example : @OMA.S_oeis_a000705.IsSHC = @Transcription.OMA.S_oeis_a000705.IsSHC := rfl
example : @OEIS705.Largest = @Transcription.OEIS705.Largest := rfl
example : @OEIS705.Member = @Transcription.OEIS705.Member := rfl
example : @OEIS705.productAt = @Transcription.OEIS705.productAt := rfl
example : @OEIS705.factor = @Transcription.OEIS705.factor := rfl
example : @OEIS705.Prefix = @Transcription.OEIS705.Prefix := rfl
example : @OEIS705.score = @Transcription.OEIS705.score := rfl
example : @OEIS705.Wins = @Transcription.OEIS705.Wins := rfl
example : @OEIS705.cut = @Transcription.OEIS705.cut := rfl
example : @OEIS705.crossing = @Transcription.OEIS705.crossing := rfl
example : @OEIS705.visits = @Transcription.OEIS705.visits := rfl
example : OMA.R_oeis_a000705_R1.H1 = Transcription.ExpectedH1 := rfl
example : OMA.R_oeis_a000705_R1.H2 = Transcription.ExpectedH2 := rfl
example : OMA.R_ColossallyAbundantNumber_alaoglu_erdos_prime_powers_rational_conjecture_R1.H1 = Transcription.DeepReference.four := rfl
example : (type_of% @OMA.R_oeis_a000705_R1.main) =
    (Transcription.ExpectedH1 → Transcription.ExpectedH2 → Transcription.OMA.S_oeis_a000705.expected) := rfl
example : Transcription.ExpectedH1 := OMA.oeisH1
example : Transcription.ExpectedH2 := OMA.oeisH2

example : True := by
  fail_if_success have : @Transcription.OMA.S_oeis_a000705.noAdjacency = @Transcription.OMA.S_oeis_a000705.expected := rfl
  fail_if_success have : @Transcription.OMA.S_oeis_a000705.wrongOrder = @Transcription.OMA.S_oeis_a000705.expected := rfl
  fail_if_success have : @Transcription.OMA.S_oeis_a000705.differentTieRule = @Transcription.OMA.S_oeis_a000705.IsSHC := rfl
  fail_if_success have : @Transcription.RestrictedH2 = @Transcription.ExpectedH2 := rfl
  fail_if_success have : @Transcription.Expected.shifted = @Transcription.OEIS705.Prefix := rfl
  fail_if_success have : @Transcription.DeepReference.badRoot = @Transcription.DeepReference.root := rfl
  fail_if_success have : @Transcription.DeepReference.badFour = @Transcription.DeepReference.four := rfl
  fail_if_success have : @Transcription.Expected.tieSwapped = @Transcription.Expected.windows := rfl
  fail_if_success have : @Transcription.Expected.wrongCount = @Transcription.OEIS705.visits := rfl
  exact True.intro
