"""Rebuild the application, compare to the detached reference and replay from an empty kernel."""
from datetime import datetime, timezone
from pathlib import Path
import csv
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys

BASE = Path(__file__).resolve().parent
REPLAY = BASE.parent / 'scripts/DependencyReplay.lean'
ROOT = 'OMA.S_wp_szpiro_s_conjecture.main'
ABC = 'OAI.NumberTheory.ABC.abc.variants.lt_constant_mul'
APP = ('Minimal', 'Conductor', 'Content', 'Triple', 'Optimize', 'Root')
TESTS = ('Reference', 'ConductorCheck', 'Compare')
AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}
CLOSURE = '6271e49a86c7d98b0d4d106094ed7d03316598f5e8cffcb43a38c0b9eec07a96'


def require(ok, reason):
    if not ok:
        raise SystemExit(reason)


def digest(path):
    with path.open('rb') as f:
        return hashlib.file_digest(f, 'sha256').hexdigest()


def now():
    return datetime.now(timezone.utc).isoformat(timespec='seconds')


def read(path):
    return json.loads(path.read_text())


def upstream(d):
    require(digest(d/'closure.json') == CLOSURE, 'unexpected source graph')
    run, done = read(d/'run.json'), read(d/'complete.json')
    require(all(done[k] == v for k, v in run.items()) and done['completed'] == 507,
            'upstream run mismatch')
    require(done['out'] == str(d) and done['entry_sha256'] == digest(d/'OAI/NumberTheory/ABC/Main.olean'),
            'moved or stale upstream build')
    for m, src in read(d/'closure.json')['modules'].items():
        item = read(d/'records'/(m+'.json'))
        rel = Path(*m.split('.'))
        require(item['module'] == m and item['exit'] == 0 and
                item['source_sha256'] == src['sha256'] == digest(d/'src'/rel.with_suffix('.lean')) and
                item['olean_sha256'] == digest(d/rel.with_suffix('.olean')), 'wrong build record '+m)
    return done


def inspect(out):
    with (out/'declarations.tsv').open() as f:
        by_name = {r['name']: r for r in csv.DictReader(f, delimiter='\t')}
    axes = {k for k, r in by_name.items() if r['kind'] == 'axiom'}
    require(axes == AXIOMS, f'axiom set {axes}')
    for k, r in by_name.items():
        require(not r['module'].startswith(('OMAStatements', 'Comparator', *TESTS)) and
                k not in ('sorryAx', 'Lean.ofReduceBool', 'Lean.ofReduceNat'),
                'forbidden dependency '+k)
    for k, mod in [(ROOT, 'Root'), (ABC, 'OAI.NumberTheory.ABC.Main'),
                   ('Szpiro.minimal_obstruction', 'Minimal'), ('Szpiro.triple', 'Triple'),
                   ('Szpiro.content_dvd', 'Content'), ('Szpiro.content_radical_dvd', 'Content'),
                   ('Szpiro.optimize', 'Optimize')]:
        r = by_name[k]
        require(r['phase'] == 'direct' and r['module'] == mod and r['kind'] == 'theorem'
                and r['body_hash'] != '-', 'missing theorem from '+mod)
    chain = [ABC]
    while chain[-1] != ROOT:
        parent = by_name[chain[-1]]['parent']
        require(parent != '-' and parent not in chain, 'bad path to abc')
        chain.append(parent)
    return dict(axioms=sorted(axes), path_to_abc=chain[::-1], closure_size=len(by_name),
                direct=sum(r['phase'] == 'direct' for r in by_name.values()),
                modules=len({r['module'] for r in by_name.values()}),
                oai_declarations=sum(r['module'].startswith('OAI.') for r in by_name.values()))


def main():
    require(len(sys.argv) == 3, 'usage: check.py UPSTREAM_DIR FRESH_OUTPUT_DIR')
    abc, out = [Path(s).resolve() for s in sys.argv[1:]]
    os.umask(0o077)
    out.mkdir(parents=True, exist_ok=False)
    lean = shutil.which('lean')
    libs = [Path(s).resolve() for s in os.environ['ML_PATH'].split(os.pathsep) if s]
    ml = os.pathsep.join(map(str, libs))
    version = subprocess.check_output([lean, '--version'], text=True).strip()
    info = upstream(abc)
    require(info['version'] == version and info['lean_path'] == str(abc)+os.pathsep+ml,
            'use the same Lean and Mathlib as upstream.py')
    require(not any((d/'OAI').exists() for d in libs), 'unexpected extra OAI tree')
    for d in [*libs, abc]:
        require(not any((d/(n+'.olean')).exists() for n in APP + TESTS), 'module collision')
    sources = {n: digest(BASE/(n+'.lean')) for n in APP + TESTS}
    results = {}
    run = dict(start=now(), pid=os.getpid(), out=str(out), cwd=str(BASE),
               lean=lean, version=version, abc_complete=digest(abc/'complete.json'),
               abc_sources=CLOSURE, sources=sources, replay_sha256=digest(REPLAY),
               driver_sha256=digest(Path(__file__)), results=results)

    def save(name):
        (out/(name+'.json')).write_text(json.dumps(run, indent=2)+'\n')

    def execute(n, cmd, search):
        path = out/(n+'.log')
        entry = dict(start=now(), command=list(map(str,cmd)), lean_path=search)
        results[n] = entry
        save('run')
        print(now(), n, flush=True)
        env = dict(os.environ, LEAN_PATH=search, LEAN_NUM_THREADS='1')
        with path.open('wb') as f:
            r = subprocess.run(cmd, cwd=BASE, stdout=f, stderr=subprocess.STDOUT, env=env)
        msg = path.read_text()
        entry.update(exit=r.returncode, end=now(), log_sha256=digest(path))
        save('run')
        require(r.returncode == 0 and "declaration uses 'sorry'" not in msg and 'sorryAx' not in msg,
                f'{n} failed\n{msg[-2200:]}')
        if msg:
            print(msg[-1400:], flush=True)
        return msg

    app_path = os.pathsep.join([str(out), ml, str(abc)])
    ref_path = out/'reference'
    ref_path.mkdir()
    for n in APP + TESTS:
        search = app_path
        dest = out
        if n in TESTS:
            dest = ref_path
            search = os.pathsep.join([str(ref_path), app_path if n == 'Compare' else ml])
        obj = dest/(n+'.olean')
        log = execute(n, [lean, '-j1', '-DautoImplicit=false', '-o', obj, n+'.lean'], search)
        results[n]['object_sha256'] = digest(obj)
        require(sources[n] == digest(BASE/(n+'.lean')), 'changed input '+n)
        if n in ('Compare', 'ConductorCheck'):
            target = ROOT if n == 'Compare' else 'SzpiroReference.N_formula'
            inventory = re.search(re.escape("'"+target+"' depends on axioms: [")+r'([^\]]*)\]', log)
            require(inventory and set(inventory.group(1).split(', ')) == AXIOMS, 'axiom check '+n)
        if n == 'Compare':
            require('Szpiro comparison passed. Both altered expressions were rejected.' in log,
                    'missing comparison receipt')
    audit = out/'audit'
    audit.mkdir()
    log = execute('replay', [lean, '-j1', '--run', REPLAY, 'Root', ROOT, 'inspect', audit], app_path)
    require('kernel_success checked=' in log and 'audit_success target='+ROOT in log,
            'incomplete replay')
    result = inspect(audit)
    for n in APP:
        require(digest(out/(n+'.olean')) == results[n]['object_sha256'], 'changed artifact '+n)
    require(upstream(abc) == info and digest(REPLAY) == run['replay_sha256'], 'changed input')
    run.update(end=now(), verdict='PASS', **result)
    save('complete')
    print('PASS', result, flush=True)


if __name__ == '__main__':
    main()
