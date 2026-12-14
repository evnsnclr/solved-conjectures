"""Compare the root type and every declaration required by the literal LTS proposition."""
from datetime import datetime, timezone
from pathlib import Path
import json
import os
import importlib.util
import sys

if not __debug__:
    sys.exit("The repository's terms.py requires enabled assertions.")
if len(sys.argv) != 4:
    sys.exit('usage: export_compare.py LITERAL_DIR PROOF_EXPORT_DIR NEW_OUT')
literal, proof, out = (Path(x).resolve() for x in sys.argv[1:])
terms = Path(__file__).resolve().parents[1]/'scripts/terms.py'
ns = 'OMA.S_wp_szpiro_s_conjecture.'
spec = importlib.util.spec_from_file_location('terms', terms)
tool = importlib.util.module_from_spec(spec)
spec.loader.exec_module(tool)
assert not tool.ALIASES
# Select the existing checker's two-binder conclusion extraction for True → T → T.
# No constant names are changed. The actual theorem is compared in full.
tool.STEP = ns + 'target'
digest = tool.digest
files = [literal/'literal.ndjson.zst', proof/'terms.ndjson.zst', terms, Path(__file__)]
out.mkdir(parents=True, exist_ok=False)
record = dict(start=datetime.now(timezone.utc).isoformat(), pid=os.getpid(),
              inputs={f.name:digest(f) for f in files})
(out/'run.json').write_text(json.dumps(record, indent=2)+'\n')
ref = tool.compute(files[0])
actual = tool.compute(files[1])
assert ref[tool.STEP][0] == 'thm' and ref[tool.STEP][2]
assert actual[ns+'main'][0] == 'thm' and actual[ns+'main'][2]
assert ns+'target' not in actual and ns+'main' not in ref
expected = ref.pop('$conditional_conclusion')[1]
observed = actual[ns+'main'][1]
shared = (ref.keys() & actual.keys())
missing = sorted(ref.keys() - shared - {ns+'target'})
changed = sorted(k for k in shared if ref[k] != actual[k])
axes = sorted(k for k in actual if actual[k][0] == 'axiom')
record.update(literal_type=expected, theorem_type=observed, shared=len(shared),
              proof_count=len(actual), reference_count=len(ref), missing=missing,
              changed=changed, axioms=axes, N_body=actual[ns+'N'][2])
(out/'comparison.json').write_text(json.dumps(record, indent=2)+'\n')
assert expected == observed, (expected, observed)
assert not missing and not changed, (missing[:10], changed[:10])
assert {ns+'N', 'WeierstrassCurve.Δ', 'WeierstrassCurve.IsMinimal',
        'WeierstrassCurve.HasMultiplicativeReduction', 'Real.rpow', 'Nat.primeFactors'} <= shared
assert axes == ['Classical.choice', 'Quot.sound', 'propext']
assert all(record['inputs'][f.name] == digest(f) for f in files)
record.update(verdict='PASS', end=datetime.now(timezone.utc).isoformat())
(out/'complete.json').write_text(json.dumps(record, indent=2)+'\n')
print('PASS', len(shared), 'shared declarations and literal target', observed)
