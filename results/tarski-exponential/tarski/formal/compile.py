"""Rebuild local Lean exports against prebuilt Lean 4.34.1 / Mathlib.

Inputs are the prepared source files from this investigation. The inherited
LEAN_PATH should include only pinned Mathlib and its package dependencies.
No Lake cache is changed. Use a fresh output directory for every invocation.
"""
import argparse, datetime, hashlib, json, os, shutil, subprocess, uuid
from pathlib import Path
HERE = Path(__file__).resolve().parent
BRIDGE = 'TarskiExponentialFunctionProblem.realSchanuelConjecture_of_schanuelConjecture'

def digest(path):
    with path.open('rb') as f:
        return hashlib.file_digest(f, 'sha256').hexdigest()

def stamp():
    return datetime.datetime.now(datetime.timezone.utc).isoformat()

def save(path, obj):
    with path.open('x') as f:
        json.dump(obj, f, indent=2)
        f.write('\n')

def main():
    p = argparse.ArgumentParser()
    p.add_argument('source', type=Path, help='directory with prepared Lean modules')
    p.add_argument('exporter', type=Path, help='lean4export compiled with Lean 4.34.1')
    p.add_argument('out', type=Path)
    p.add_argument('--real-only', action='store_true')
    opt = p.parse_args()
    src, exporter, out = map(Path.resolve, [opt.source, opt.exporter, opt.out])
    version = subprocess.check_output(['lean', '--version'], text=True)
    if 'version 4.34.1,' not in version:
        raise RuntimeError(version)
    env = dict(os.environ, LEAN_PATH=str(out) + os.pathsep + os.environ['LEAN_PATH'])
    out.mkdir()
    sources = json.loads((HERE / 'lean-sources.json').read_text())
    if opt.real_only:
        sources = {'RealBridge.lean': sources['RealBridge.lean']}
    plan = []
    for name, sha in sources.items():
        directory = HERE if name in ('RealBridge.lean', 'Frozen.lean', 'Countable.lean') else src
        dst = out / name
        dst.parent.mkdir(exist_ok=True, parents=True)
        shutil.copyfile(directory / name, dst)
        if digest(dst) != sha:
            raise RuntimeError(f'Source digest mismatch on {name}')
        cmd = ['lean', '-j2']
        if name in ('Base.lean', 'Root.lean', 'Countable.lean'):
            cmd.append('-DautoImplicit=false')
        cmd.extend(['-R', str(out), '-o', str(dst.with_suffix('.olean')), str(dst)])
        plan.append((cmd, dst.with_suffix('.log').name))
    plan.append(([str(exporter), 'RealBridge', '--', BRIDGE], 'real-local.ndjson'))
    if not opt.real_only:
        plan.append(([str(exporter), 'Root', '--', BRIDGE, 'TarskiDC.of_semantic',
                      'TarskiDC.dc_model_iff', 'TarskiDC.signed_search'], 'joint-local.ndjson'))
        plan.append(([str(exporter), 'Countable', '--', 'TarskiCountable.of_nat_case',
                      'TarskiCountable.nat_case_iff_step'], 'countable-local.ndjson'))
    run = uuid.uuid4().hex
    save(out / 'intent.json', dict(id=run, cwd=str(out), version=version, inputs=sources,
         commands=plan, purpose='Rebuild Lean exports of pinned local modules',
         lean_path=env['LEAN_PATH'], exporter_sha256=digest(exporter), disk_free=shutil.disk_usage(out).free))
    save(out / 'start.json', dict(id=run, start=stamp(), pid=os.getpid()))
    rc = 1
    try:
        for cmd, target in plan:
            print(target, flush=True)
            with (out / target).open('xb') as f:
                subprocess.run(cmd, cwd=out, check=True, env=env, stdout=f)
        rc = 0
    finally:
        hashes = {target:digest(out / target) for _, target in plan if (out / target).is_file()}
        save(out / 'end.json', dict(id=run, end=stamp(), status=rc, outputs=hashes))
if __name__ == '__main__':
    main()
