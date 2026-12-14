"""Build Vojta.Main using the scheduler in results/erdos-ulam/build.py.
Set OPENAI_LEAN to the pinned lean/ tree. Optionally set OAI_OBJECTS to
a read-only cache. Object provenance is unverified. Replay separately.
"""
from pathlib import Path
import importlib.util, json, os, sys
here = Path(__file__).resolve().parent
driver = here.parents[1] / 'results/erdos-ulam/build.py'
spec = importlib.util.spec_from_file_location('collection', driver)
b = importlib.util.module_from_spec(spec)
spec.loader.exec_module(b)
manifest = here/'openai.json'
obj = os.environ.get('OAI_OBJECTS')
target = 'OAI.NumberTheory.Vojta.Main'


def sources(pinned):
    b.require(not pinned, 'Use Lean 4.34.1 for Vojta.Main')
    plan = b.read(manifest)
    b.require(plan['pin'] == b.PIN and plan['root'] == target, 'pin')
    code = {}
    pending = [target]
    while pending:
        m = pending.pop()
        if m in code:
            continue
        src = Path(os.environ['OPENAI_LEAN']) / b.rel(m, 'lean')
        data = src.read_bytes()
        b.require(b.digest(data) == plan['sha256'][m], m)
        code[m] = data.decode()
        pending.extend(n for n in b.IMPORT.findall(code[m]) if n.startswith('OAI.'))
    b.require(code.keys() == plan['sha256'].keys() and len(code) == 1266, 'wrong closure')
    return code


def cache(deps, inputs):
    inherited = {}
    for m in deps:
        base = Path(obj) / b.rel(m, 'olean')
        if not all(Path(str(base) + e).is_file() for e in ['', '.private', '.server']):
            continue
        if not base.with_suffix('.ir').is_file():
            continue
        hashes = {str(path.relative_to(obj)): b.sha(path)
                  for path in base.parent.glob(base.stem+'.*')
                  if path.is_file() and path.suffix in ['.olean','.ir','.private','.server','.sig']}
        inherited[m] = dict(run='external-cache', source=inputs[m], objects=hashes,
            receipt=b.digest(json.dumps(hashes,sort_keys=True).encode()))
    while True:
        available = {m: r for m,r in inherited.items() if deps[m] <= inherited.keys()}
        if available.keys() == inherited.keys():
            return available
        inherited = available


def adapt():
    # Keep the collection's scheduler, records and integrity checker.
    text = driver.read_text()
    replacements = [
        ('code = sources(args.pinned)', 'code = bl_sources(args.pinned)'),
        ('inherited = len(done)', '''if not args.parent and bl_obj:
        done = bl_cache(deps, inputs)
        parent_info = dict(external_cache=bl_obj, provenance="unverified objects")
    inherited = len(done)'''),
        ('(prev / "lib" / name).resolve()', '((prev / "lib" if args.parent else Path(bl_obj)) / name).resolve()'),
        ('"Verify the Erdős–Ulam disproof from source"', '"Build pinned OpenAI Vojta.Main and imports"'),
        ('driver=sha(__file__)', 'driver=sha(__file__), adapter=sha(bl_script), inventory=sha(bl_manifest)'),
    ]
    for old,new in replacements:
        b.require(text.count(old)==1, old)
        text = text.replace(old,new)
    env = dict(__name__='collection', __file__=str(driver), bl_sources=sources,
               bl_obj=obj, bl_cache=cache, bl_script=__file__, bl_manifest=manifest)
    exec(compile(text, str(driver), 'exec'),env)
    return env['main']()


if __name__ == '__main__':
    os.umask(0o077)
    sys.exit(adapt())
