#!/bin/bash
# Export just the proved root. Run Nanoda on precisely that byte stream.
set -euo pipefail
umask 077
here=$(cd "$(dirname "$0")" && pwd -P)
abc=$(cd "$1" && pwd -P)
proof=$(cd "$2" && pwd -P)
mkdir "$3"
out=$(cd "$3" && pwd -P)
: "${ML_PATH:?Mathlib paths}" "${EXPORT:?absolute lean4export}" "${NANODA:?absolute nanoda_bin}"
export LEAN_PATH="$proof:$ML_PATH:$abc"
export LEAN_SYSROOT="$(lean --print-prefix)" LEAN_NUM_THREADS=1
target=OMA.S_wp_szpiro_s_conjecture.main
cd "$out"
python3 -IB - "$here" "$proof" "$abc" "$target" <<'PY'
from datetime import datetime, timezone
import hashlib, json, os, sys
from pathlib import Path
base, proof, abc = map(Path, sys.argv[1:4])
target = sys.argv[4]
def sha(p):
    with open(p, 'rb') as f:
        return hashlib.file_digest(f, 'sha256').hexdigest()
done = json.loads((proof/'complete.json').read_text())
if done['verdict'] != 'PASS' or done['abc_complete'] != sha(abc/'complete.json'):
    sys.exit('wrong run')
for n in ('Minimal', 'Conductor', 'Content', 'Optimize', 'Triple', 'Root'):
    if sha(proof/(n+'.olean')) != done['results'][n]['object_sha256']:
        sys.exit('wrong proof input '+n)
cfg = json.loads((base.parent/'scripts/config.json').read_text())
cfg['pp_declars'] = [target,'OMA.S_wp_szpiro_s_conjecture.N',
    'OAI.NumberTheory.ABC.abc.variants.lt_constant_mul', 'Szpiro.content_radical_dvd',
    'Szpiro.minimal_obstruction', 'Szpiro.optimize']
Path('config.json').write_text(json.dumps(cfg, indent=2)+'\n')
paths = [base/'external.sh', proof/'complete.json', proof/'Root.olean', abc/'complete.json',
         os.environ['EXPORT'], os.environ['NANODA'], 'config.json']
rec = dict(start=datetime.now(timezone.utc).isoformat(), cwd=os.getcwd(), pid=os.getppid(),
           lean_path=os.environ['LEAN_PATH'], hashes={str(p):sha(p) for p in paths})
Path('run.json').write_text(json.dumps(rec, indent=2)+'\n')
PY
"$EXPORT" Root -- "$target" 2>export.log | zstd -T1 -3 -q -o terms.ndjson.zst
test ! -s export.log
touch printed.txt
zstd -qdc terms.ndjson.zst | "$NANODA" config.json >checker.log 2>&1
cat checker.log
python3 -IB - <<'PY'
import hashlib, json, re
from datetime import datetime, timezone
from pathlib import Path
def sha(p):
    with open(p, 'rb') as f:
        return hashlib.file_digest(f, 'sha256').hexdigest()
r = json.loads(Path('run.json').read_text())
cfg = json.loads(Path('config.json').read_text())
count = re.fullmatch(r'Checked (\d+) declarations with no errors\s*', Path('checker.log').read_text())
pp = Path('printed.txt').read_text()
if not count or not all(n in pp for n in cfg['pp_declars'] + cfg['permitted_axioms']):
    raise SystemExit('unexpected checker report')
if any(sha(p) != h for p,h in r['hashes'].items()):
    raise SystemExit('changed input')
r.update(end=datetime.now(timezone.utc).isoformat(), checked=int(count[1]), verdict='PASS',
         outputs={p:sha(p) for p in ['terms.ndjson.zst','printed.txt','checker.log','export.log']})
Path('complete.json').write_text(json.dumps(r, indent=2)+'\n')
PY
