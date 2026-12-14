"""Offline replay of MO 21003. Use --root for the unconditional disproof."""
from pathlib import Path
import csv
import json
import os
import runpy
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
EU = ROOT / 'results/erdos-ulam'
SCRIPTS = ROOT / 'scripts'
scheduler = runpy.run_path(str(EU/'build.py'))
cert = runpy.run_path(str(EU/'certificate.py'))
replay = cert['replay']
require, record, sha, check, save, axioms = (replay[k] for k in
    ('require','record','sha','check','save','AXIOMS'))
base = '--base' in sys.argv
exact = '--root' in sys.argv
adjoints = exact or '--adjoints' in sys.argv
high = adjoints or '--high' in sys.argv
curves = high or '--curves' in sys.argv
require(sum(flag in sys.argv for flag in ('--base','--curves','--high','--adjoints','--root')) <= 1,
        'choose one proof root')
module_name = 'Correspondence' if base else 'Cases'
root = 'MO21003.checked_correspondence' if base else 'MO21003.cases_correspondence'
if curves:
    module_name, root = 'CurveRoot', 'MO21003.curve_correspondence'
if high:
    module_name, root = 'HighRoot', 'MO21003.high_correspondence'
if adjoints:
    module_name, root = 'AdjointRoot', 'MO21003.adjoint_correspondence'
if exact:
    module_name, root = 'ExactRoot', 'OMA.disproof'
references = ['Reference21003.' + n for n in ('expected','positive','injectiveOnly')]
main = 'OAI.NumberTheory.Vojta.'
sampler = 'OAI.NumberTheory.Transcendence.PeriodRelations.Hilbert.Univariate.sample'
imports = {main + n : main + 'Main' for n in ('geometric_and_arithmetic_setup','strong_bombieri_lang')}
imports[sampler] = sampler.split('Univariate')[0] + 'Sampling'
required = [root, 'MO21003.RemainingGeometry', 'MO21003.constraints',
    'MO21003.weakBombieriLangRat', 'MO21003.primitive_of_surjective',
    'MO21003.generic_affine_geometric', 'MO21003.pencil_degree_ge_three',
    'MO21003.no_fourth_lift', 'MO21003.inverse_dense', 'MO21003.generic_rigidity',
    'MO21003.general_type_of_ratios', 'MO21003.equation_of_model',
    'MO21003.no_field_model', 'MO21003.germ_point', *imports]
if not base:
    required.extend('MO21003.' + n for n in (
        'checked_correspondence', 'geometry_of_cases', 'PencilCases',
        'HasGenusOneChart.alternate_point', 'orbit_residual', 'model_of_forms',
        'smooth_cover', 'smooth_model', 'cover_dimension', 'Primitive.cover_field',
        'Primitive.cover_fg', 'independent_on_cover', 'adjoints_of_poles'))
if curves:
    required = [n for n in required if n.removeprefix('MO21003.') not in {
        'geometry_of_cases', 'PencilCases', 'HasGenusOneChart.alternate_point', 'orbit_residual'}]
    required.extend('MO21003.' + n for n in (
        'CurveGeometry', 'geometry_of_curves', 'genus_restriction', 'pencil_separating_chart',
        'rr_small_projection', 'rr_degree_two_projection', 'rr_pole_projection'))
    imports.update({'FunctionField.Chart.' + name: 'RiemannRoch.' + mod for name,mod in [
        ('riemann_roch','RiemannRochTheorem.Basic'),
        ('finrankAdjoin_le_deg_polar','Genus.Polar')]})
    required += [n for n in imports if n.startswith('FunctionField.Chart.')]
if high:
    required.extend('MO21003.' + n for n in (
        'HighGenusForms', 'curves_of_high', 'curve_correspondence', 'genus_one_alternate',
        'genus_one_embedding', 'wronskian_solution', 'residual_point', 'residual_character',
        'residual_embedding', 'alternate_of_embedding', 'filtered_dimension', 'graded_unit',
        'PoleFiltration.section_dimension', 'PoleFiltration.field_parameter',
        'PoleFiltration.mul_mem_iff', 'PoleFiltration.polar_degree_large'))
    d = 'OAI.NumberTheory.Transcendence.FieldDerivation.derivation_of_independent'
    imports[d] = 'OAI.NumberTheory.Transcendence.Shared.FieldDerivation'
    required.append(d)
if adjoints:
    required = [n for n in required if n.removeprefix('MO21003.') not in {
        'CurveGeometry', 'geometry_of_curves', 'pencil_separating_chart',
        'HighGenusForms', 'curves_of_high', 'curve_correspondence'}]
    required.extend('MO21003.' + n for n in (
        'AdjointExistence', 'AllChartsLarge', 'RationalAdjoints', 'AtInfinity', 'PoleTest',
        'geometry_of_adjoint_existence', 'RationalAdjoints.cover_forms', 'scalar_of_pole_test',
        'exists_critical_polynomial', 'weighted_regular', 'regular_affine_branch',
        'AtInfinity.regular', 'PoleTest.bound', 'TaylorOrder.jacobian_le',
        'TaylorOrder.normalized_bound', 'TaylorOrder.root_distance', 'TaylorOrder.partial_fraction',
        'stalk_data', 'regular_genericVolume_iff', 'coverforms_of_scalar', 'poles_of_two',
        'small_ratio', 'on_cover_equation', 'genericVolume_ne_zero'))
forbidden = ['sorryAx','OMA.S_mo_21003.main','OMA.disproof','OMA.solution','Lean.ofReduceBool']
if exact:
    forbidden.remove(root)
    forbidden.extend(['MO21003.checked_correspondence','MO21003.adjoint_correspondence'])
    required.remove('MO21003.checked_correspondence')
    required.extend('MO21003.' + name for name in (
        'no_pairing', 'adjoint_existence', 'normalized_shear', 'shearX_transcendental',
        'pencil_chart_at', 'shearU_gen', 'monic_chart', 'chartQ_derivative_ne',
        'two_generic_adjoints', 'one_lift', 'generic_of_trace', 'coefficient_pair',
        'trace_adjoint_bound', 'AdjointBound.clear', 'generic_embedding',
        'InfinityLattice.trace_family', 'InfinityLattice.moment_injective',
        'InfinityLattice.exists_functionals', 'InfinityLattice.exists_representative',
        'InfinityLattice.strict_of_trace', 'TraceAdjoint.at_root', 'TraceAdjoint.at_generator',
        'small_conjugates_of_trace', 'critical_value_infinity', 'StrictAdjoint.affine_coeff_constant',
        'StrictAdjoint.transfer', 'rationalAdjoints_of_generic_coefficients',
        'sheared_pole_test', 'splitAt_of_strict', 'finite_coordinate_pole'))
scripts = [Path(__file__), EU/'build.py', EU/'certificate.py']


def environment(build, module):
    plan, end = scheduler['inspect'](build)
    require(not end['failed'] and not end['blocked'], 'build failed')
    scope = plan['scope']
    lean = Path(scope['lean'])
    require(sha(lean) == scope['compiler'] and not scope['pinned'], 'compiler')
    require(plan['source']['OMAStatements.S_mo_21003'] ==
            'a423fd33239a2c062f9d126c41ece33248107613269b969f4c8f2c1ff9180c3e', 'target')
    os.environ['LEAN_SYSROOT'] = str(lean.parent.parent)
    paths = [str(build/'lib'), *scope['paths']]
    inputs = [*scripts, lean, build/'end.json', build/'plan.json', build/'lib'/(module+'.olean')]
    return str(lean), paths, inputs


def read_inventory(folder):
    kinds = dict(inductive='types', constructor='ctors', recursor='recs', theorem='thm',
        definition='def', opaque='opaque', quotient='quot', axiom='axiom')
    direct, origin, names = set(), {}, {}
    with (folder/'declarations.tsv').open() as fin:
        for r in csv.DictReader(fin,delimiter='\t',quoting=csv.QUOTE_NONE):
            n = r['name']
            require(n not in names and r['partial'] == r['unsafe'] == 'false',n)
            names[n] = kinds[r['kind']]
            origin[n] = r['module']
            if r['phase'] == 'direct':
                direct.add(n)
    require(set(required) <= direct, 'Missing ' + str(set(required) - direct))
    require(set(forbidden).isdisjoint(names), 'forbidden proof dependency')
    require({k for k,v in names.items() if v == 'axiom'} == set(axioms), 'axioms')
    require(not any(v.startswith('OMAStatements.') for v in origin.values()), 'statement use')
    require(origin[root] == module_name and names[root] == 'thm', 'unexpected root')
    require(all(origin[n] == v for n,v in imports.items()), 'OpenAI origin')
    require(all(names[n] == 'thm' for n in imports if n != sampler), 'BL origin')
    modules = {l.split('\t')[0] for l in (folder/'modules.tsv').read_text().splitlines()}
    require(set(origin.values()) == modules, 'origins')
    return names, dict(root=root, direct=len(direct), support=len(names)-len(direct),
        declarations=len(names), modules=len(modules), axioms=axioms,
        oai_declarations=sum(m.startswith('OAI.') for m in origin.values()),
        oai_modules=sum(m.startswith('OAI.') for m in modules),
        required=required, excluded=forbidden, names_and_kinds_sha256=cert['fingerprint'](names))


def kernel(build, folder):
    lean, paths, inputs = environment(build, module_name)
    audit = SCRIPTS/'DependencyReplay.lean'
    cmd = [lean,'-j1','--run',str(audit),module_name,root,'inspect',str(folder)]
    folder.mkdir(parents=True)
    def work(codes):
        log = folder/'kernel.log'
        with log.open('xb') as f:
            codes.append(subprocess.run(cmd,cwd=folder,stdout=f,stderr=subprocess.STDOUT).returncode)
        txt = log.read_text()
        print(txt[-1700:],flush=True)
        require(codes == [0] and 'kernel_success checked=' in txt and
                'audit_success target='+root+' mode=inspect' in txt, 'kernel')
        _, result = read_inventory(folder)
        require('kernel_success checked='+str(result['declarations'])+' generated_extras=0' in txt,
                'replay count')
        save(folder/'inventory.json', result)
    record(folder, 'Replay the complete proof in an empty Lean kernel at trust zero',
           [cmd], [audit,*inputs], paths, ['kernel.log','declarations.tsv','modules.tsv','inventory.json'], work)


def export(build, folder, reference):
    module = 'Reference' if reference else module_name
    _, paths, inputs = environment(build, module)
    exporter = Path(os.environ['EXPORTER']).resolve()
    zstd = shutil.which('zstd')
    cmds = [[str(exporter),module,'--',*(references if reference else [root])],
            [zstd,'-q','-T1','-3','-o','terms.ndjson.zst']]
    folder.mkdir(parents=True)
    def work(codes):
        with (folder/'export.log').open('xb') as f:
            with subprocess.Popen(cmds[0],cwd=folder,stdout=subprocess.PIPE,stderr=f) as proc:
                compress = subprocess.Popen(cmds[1],cwd=folder,stdin=proc.stdout,stderr=f)
                proc.stdout.close()
                codes.extend([proc.wait(),compress.wait()])
        require(codes == [0,0] and (folder/'export.log').stat().st_size == 0 and
                (folder/'terms.ndjson.zst').stat().st_size > 100,'export')
    record(folder, 'Export '+module+' for independent kernel checking',cmds,
           [*inputs,exporter,zstd],paths,['export.log','terms.ndjson.zst'],work)


def accepted(folder):
    _, end = check(folder)
    require(end['result']=='PASS' and not any(end['exits']),folder)
    return folder/'terms.ndjson.zst'


def nanoda(archive, folder, ref):
    fn = cert['nanoda']
    # Use precisely the collection's strict checker policy for both streams.
    fn.__globals__['NEEDED'] = references if ref else [root,'MO21003.RemainingGeometry',
        'MO21003.constraints','MO21003.weakBombieriLangRat', *imports]
    if not ref and exact:
        fn.__globals__['NEEDED'].extend('MO21003.' + name for name in (
            'no_pairing', 'adjoint_existence', 'two_generic_adjoints', 'generic_of_trace',
            'InfinityLattice.trace_family', 'InfinityLattice.strict_of_trace',
            'StrictAdjoint.transfer', 'rationalAdjoints_of_generic_coefficients'))
    if not ref and curves:
        if adjoints:
            fn.__globals__['NEEDED'].extend('MO21003.' + name for name in (
                'AdjointExistence', 'AllChartsLarge', 'RationalAdjoints', 'AtInfinity', 'PoleTest',
                'SplitAt', 'SplitAtOver', 'geometry_of_adjoint_existence', 'weighted_regular',
                'regular_affine_branch', 'TaylorOrder.jacobian_le', 'exists_critical_polynomial'))
        else:
            fn.__globals__['NEEDED'].extend(['MO21003.CurveGeometry','MO21003.geometry_of_curves'])
        fn.__globals__['NEEDED'].extend(['MO21003.genus_restriction','MO21003.rr_small_projection','MO21003.PoleCondition',
            'MO21003.smooth_cover'])
        if high:
            if not adjoints:
                fn.__globals__['NEEDED'].append('MO21003.HighGenusForms')
            fn.__globals__['NEEDED'].extend(['MO21003.genus_one_alternate',
                'MO21003.genus_one_embedding','MO21003.residual_point','MO21003.wronskian_solution',
                'MO21003.PoleFiltration.section_dimension','MO21003.CoverForms'])
    elif not ref and not base:
        fn.__globals__['NEEDED'].extend(['MO21003.PencilCases','MO21003.PoleCondition',
            'MO21003.geometry_of_cases','MO21003.smooth_cover'])
    fn(accepted(archive),'proof',folder)


def compare(kernel_dir, actual, ref, folder):
    require(__debug__,'Python assertions required')
    accepted(kernel_dir)
    proof, reference = accepted(actual), accepted(ref)
    script = SCRIPTS/'terms.py'
    code = script.read_text()
    terms = dict(__file__=str(script), __name__='fingerprint')
    if not exact:
        require(code.count('range(2)') == 1, 'unexpected fingerprint script')
        # The historical implications have one explicit geometric premise.
        code = code.replace('range(2)','range(1)')
    exec(compile(code, str(script), 'exec'),terms)
    if not exact:
        terms['STEP'] = root
    require(not terms['ALIASES'], 'name substitutions')
    folder.mkdir(parents=True)
    def work(codes):
        expected = terms['compute'](reference)
        table = terms['compute'](proof)
        conclusion = table[root][1] if exact else table.pop('$conditional_conclusion')[1]
        if exact:
            require(table[root][0]=='thm' and table[root][2] is not None, 'missing proof')
            require(table['MO21003.no_pairing'][1] == conclusion, 'standalone type')
        names, inv = read_inventory(kernel_dir)
        require(names == {k:v[0] for k,v in table.items()},'export coverage')
        common = table.keys() & expected.keys()
        require(common and all(table[k] == expected[k] for k in common), 'common declarations')
        values = [expected[k][2] for k in references]
        require(len(set(values)) == 3 and conclusion == values[0],'statement')
        save(folder/'comparison.json',dict(proof=sha(proof),reference=sha(reference),
            declaration_count=inv['declarations'],shared=len(common),different=0,
            hypothesis_count_removed=0 if exact else 1,
            **({'exact_conclusion':conclusion} if exact else {'conditional_conclusion':conclusion}),
            independent_definitions=dict(zip(references,values)),type=table[root][1],
            proof_table_sha256=cert['fingerprint'](table)))
        codes.append(0)
    purpose = 'Compare full OMA.disproof and no_pairing types' if exact else 'Compare conditional conclusion'
    record(folder, purpose + ' with Mathlib-only definitions',
           [[sys.executable,'-IB',str(Path(__file__).resolve()),'compare', *(['--base'] if base else []),
             *(['--root'] if exact else ['--adjoints'] if adjoints else ['--high'] if high else ['--curves'] if curves else []),
             *map(str,[kernel_dir,actual,ref,folder])]],
           [*scripts,script,proof,reference,kernel_dir/'end.json',kernel_dir/'declarations.tsv',
            kernel_dir/'modules.tsv'],[],['comparison.json'],work)


if __name__ == '__main__':
    os.umask(0o077)
    action = sys.argv[1]
    if action in ("kernel","export","nanoda","compare") and not exact:
        raise SystemExit("Use --root to verify the disproof")
    args = [Path(x).resolve() for x in sys.argv[2:] if x not in ('--base','--curves','--high','--adjoints','--root')]
    if action == 'kernel':
        kernel(*args)
    elif action in ('export','reference'):
        export(*args, reference=(action=='reference'))
    elif action in ('nanoda','nanoda-ref'):
        nanoda(*args, ref=(action=='nanoda-ref'))
    elif action == 'compare':
        compare(*args)
    elif action == 'inspect':
        for folder in args:
            check(folder)
    else:
        raise ValueError(action)
