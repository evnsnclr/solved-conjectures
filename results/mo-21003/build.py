"""Build the exact disproof with the Riemann–Roch sources on Lean 4.34.1."""
import os
from pathlib import Path
import runpy
import sys

here = Path(__file__).resolve().parent
adapter = runpy.run_path(str(here/'build_bl.py'))
b = adapter['b']
proof = 'MO21003.checked_correspondence'
statement = 'OMAStatements.S_mo_21003'
frozen = 'a423fd33239a2c062f9d126c41ece33248107613269b969f4c8f2c1ff9180c3e'
sampler = {
    'Modularity.Switch.Interpolation':
        '538a2959e299e6f157afc4404ae5171fb5bef667e4a84c74b33e545fd0c65f03',
    'PeriodRelations.Hilbert.Sampling':
        '41f43fa0ae095060c2b03cb27563a3fe236eaf3382ea01a902d0324d03a2f153',
}


curves = '--curves' in sys.argv
curve_dir = here/'curve'


def integrated_sources(pinned):
    code = {} if pinned else adapter['sources'](False)
    if not pinned:
        for dep, h in sampler.items():
            m = 'OAI.NumberTheory.Transcendence.' + dep
            path = Path(os.environ['OPENAI_LEAN']) / b.rel(m, 'lean')
            b.require(b.sha(path) == h, m)
            code[m] = path.read_text()
    target = Path(os.environ['FROZEN_TARGET'])
    b.require(b.sha(target) == frozen, 'statement')
    code[statement] = target.read_text()
    for src in here.glob('*.lean'):
        m = src.stem
        if m in ('Descent', 'Rigidity', 'Quadratic') or (m == 'Core33') == pinned:
            code[m] = src.read_text()
    if curves:
        b.require(not pinned, 'Li port uses 4.34.1')
        extra = runpy.run_path(str(curve_dir/'port.py'))['sources']()
        b.require(code.keys().isdisjoint(extra), 'duplicate source')
        code.update(extra)
    return code


def main():
    src = adapter['driver'].read_text()
    # Keep the existing input, dependency, parent reuse and output checks.
    # Permit only the exact frozen statement's existing admitted body.
    for old, new in [
        ('args = parser.parse_args()', 'parser.add_argument("--curves", action="store_true")\n    args = parser.parse_args()'),
        ('code = sources(args.pinned)', 'code = integrated_sources(args.pinned)'),
        ('anchors = ["Mathlib"] + ([FC, "FormalConjecturesUtil"] if args.pinned else [])', 'anchors = ["Mathlib"]'),
        ('Verify the Erdős–Ulam disproof from source',
         'Build the MO 21003 disproof'),
        ('driver=sha(__file__)', 'driver=sha(__file__), adapter=sha(integrated_script), '
         'dependency_adapter=sha(dependency_script), inventory=sha(bl_manifest)'),
        ('if m in ("Official", "Standalone"):',
         '''if m == frozen_module:
            ok = code == 0 and obj.is_file() and "uses `sorry`" in txt
        if m in ("Correspondence", "Core33"):
            theorem = correspondence if m == "Correspondence" else "MO21003.core_consequences"'''),
        (''' "'OMA.disproof' depends on axioms:''', ''' f"'{theorem}' depends on axioms:'''),
        ('"-o", str(obj), str(f)]','''"-o", str(obj), str(f)]
            if not m.startswith(("OAI.", "RiemannRoch.")) and m != frozen_module:
                cmds[m].append("-DwarningAsError=true")''')
    ]:
        b.require(src.count(old) == 1, old)
        src = src.replace(old, new)
    if curves:
        src = src.replace('inventory=sha(bl_manifest)', 'inventory=sha(bl_manifest), '
            'curve_port={p.name:sha(p) for p in curve_files}, curves=True')
    env = dict(curve_files=[curve_dir/n for n in ['port.py','rr.patch','rr.json']], __name__='collection', __file__=str(adapter['driver']),
               integrated_sources=integrated_sources, integrated_script=__file__,
               dependency_script=adapter['__file__'], bl_manifest=adapter['manifest'],
               frozen_module=statement, correspondence=proof)
    exec(compile(src, env['__file__'], 'exec'), env)
    return env['main']()


if __name__ == '__main__':
    os.umask(0o077)
    if "--inspect" not in sys.argv and (not curves or "--pinned" in sys.argv):
        raise SystemExit("Use --curves with Lean 4.34.1")
    sys.exit(main())
