"""Explicit OEIS A000705 targets for the independent exported proof and its reference."""
root='OMA.S_oeis_a000705.main'
ns='OMA.R_oeis_a000705_R1'
pred='OMA.S_oeis_a000705.IsSHC'
ae='ColossallyAbundantNumber.alaoglu_erdos_prime_powers_rational_conjecture'
up='OAI.NumberTheory.Transcendence.Exponential.four_exponentials_conjecture'
deep_ns='OMA.R_'+ae.replace('.','_')+'_R1'
extra=['OEIS705.'+n for n in ['one_isSHC','two_isSHC','member_iff','has_maximum','infinite',
    'consecutive','first_factor','a000705','prefix_characterization','same_exponent','no_three',
    'all_iff_largest','boundary_tie','crossing_wins','first_window_check','parameter_windows',
    'valuation_visits','threshold_order']]
targets=[root]+extra
required=targets+[ns+'.main',ns+'.adjacent_common_support',ns+'.shc_common_exponent',
    'OMA.oeisH1','OMA.oeisH2','OMA.threshold_base_two',ae,deep_ns+'.main','OMA.fourForR1',
    'OMA.originalH2',up,'OAI.NumberTheory.Transcendence.Exponential.LogAI.assembled',
    'OAI.NumberTheory.Transcendence.MixedTate.FourExponentials.assembled',
    'OAI.NumberTheory.Transcendence.MixedTate.FourExponentials.assemblyStep']
# Reference definition body compared to proof-side theorem type.
statements={'OMA.S_oeis_a000705.expected':root,'DeepReference.root':ae,'DeepReference.four':up,
    'Expected.member':'OEIS705.member_iff','Expected.literal':'OEIS705.consecutive',
    'Expected.infinite':'OEIS705.infinite','Expected.first':'OEIS705.first_factor',
    'Expected.product':'OEIS705.a000705','Expected.prefixResult':'OEIS705.prefix_characterization',
    'Expected.historical':'OEIS705.all_iff_largest','Expected.boundary':'OEIS705.boundary_tie',
    'Expected.initialAligned':'OEIS705.first_window_check','Expected.windows':'OEIS705.parameter_windows',
    'Expected.valuation':'OEIS705.valuation_visits','Expected.enumeration':'OEIS705.threshold_order',
    'Expected.singleton':'OEIS705.one_isSHC','Expected.double':'OEIS705.two_isSHC',
    'Expected.attaining':'OEIS705.has_maximum','Expected.joint':'OEIS705.same_exponent',
    'Expected.atMostTwo':'OEIS705.no_three','Expected.atCrossing':'OEIS705.crossing_wins'}
# Compare the two abstract hypotheses by definition body, not the name of the proposition.
hypotheses={'ExpectedH1':ns+'.H1','ExpectedH2':ns+'.H2'}
definitions=[pred]+['OEIS705.'+n for n in ['Largest','Member','productAt','factor','Prefix','score','Wins','cut','crossing','visits']]
controls={'OMA.S_oeis_a000705.noAdjacency':'OMA.S_oeis_a000705.expected',
 'OMA.S_oeis_a000705.wrongOrder':'OMA.S_oeis_a000705.expected',
 'OMA.S_oeis_a000705.differentTieRule':pred,'RestrictedH2':'ExpectedH2',
 'Expected.shifted':'OEIS705.Prefix','DeepReference.badRoot':'DeepReference.root',
 'DeepReference.badFour':'DeepReference.four',
 'Expected.tieSwapped':'Expected.windows','Expected.wrongCount':'OEIS705.visits'}
types=list(statements)+list(hypotheses)+definitions+list(controls)
ax=['propext','Classical.choice','Quot.sound']
if __name__=='__main__':
    import sys
    assert sys.argv[1] in ('reference','proof')
    print(*({'reference':types,'proof':targets}[sys.argv[1]]),sep='\n')
