"""Replay an exported proof of the exact indexed theorem with the user's local Nanoda."""
from pathlib import Path
import argparse, datetime, hashlib, json, os, re, runpy, shutil, subprocess, sys
if not __debug__:raise SystemExit('Python assertions must be enabled')
os.umask(0o077)
here=Path(__file__).resolve().parent
p=argparse.ArgumentParser()
p.add_argument('--hash-only',action='store_true')
p.add_argument('--checker',type=Path,help='Nanoda binary built as described in the README')
p.add_argument('--out',type=Path,help='New directory to store local logs and a receipt')
a=p.parse_args()
target='Erdos364.erdos_364.variants.strong'
deep='OAI.NumberTheory.Vojta.Unbounded.LinearForms.uniformFormsBound'
correct='360b36d2449daf013843153ea90b8e259c3a538a751daa79de2d252fda804566'
allowed={'propext','Classical.choice','Quot.sound'}
def sha(f):
    with f.open('rb') as r:return hashlib.file_digest(r,'sha256').hexdigest()
def require(ok,reason):
    if not ok:raise RuntimeError(reason)
def stamp():return datetime.datetime.now(datetime.timezone.utc).isoformat(timespec='seconds')
def load(f):return json.loads(f.read_text())
def report(s):print(s,flush=True)
manifest={}
for line in (here/'SHA256SUMS').read_text().splitlines():
    h,name=line.split('  ',1)
    path=here/name
    require(name==path.name and name not in manifest and not path.is_symlink() and sha(path)==h,name)
    manifest[name]=h
required={'README.md','build_checker.py','crates.tar','terms.py','verify.py','Literal.lean','literal.ndjson.zst','proof.ndjson.zst',
         'spec.json','config.json','erdos-364-strong.bib','erdos-364-strong-proof.tar.gz','nanoda_lib.tar.gz',
         'LICENSE-FormalConjectures','LICENSE-OpenAI-Lean','LICENSE-Mathlib','NOTICE.txt'}
require(set(manifest)==required,'unexpected or missing files')
spec=load(here/'spec.json')
proof=here/'proof.ndjson.zst'
require(spec['theorem']==target and spec['type_sha256']==correct and spec['archive_sha256']==manifest[proof.name],'proof identity')
require(manifest['literal.ndjson.zst']=='2a5a452efda9a30f981df607216aabb43063cc257d3c28e52389d405abe33d62','reference identity')
require(manifest['nanoda_lib.tar.gz']=='beaea6ee34af53036ac46e87fd8cb1d8040cce8520ff1a958a85e5b09d94391b','checker source')
require(manifest['erdos-364-strong-proof.tar.gz']=='29fc8753c42768b99112c0559e7de22e40f7181e12560ac7ed86d1606991f6e9','Lean source archive')
config=load(here/'config.json')
require(config['use_stdin'] is True and config['pp_output_path']=='printed.txt' and
        config['unsafe_permit_all_axioms'] is False and config['unpermitted_axiom_hard_error'] is True and
        config['unknown_pp_declar_hard_error'] is True and set(config['permitted_axioms'])==allowed and
        {target,deep,'Gap364.log_bound','Gap364.apply_forms','Gap364.finish','Nat.Full','Nat.Powerful'}==
        set(config['pp_declars']),'checker configuration')
report('PASS integrity of '+str(len(manifest))+' supplied files')
if a.hash_only:sys.exit()
require(a.out is not None and a.checker is not None,'specify --out and --checker')
exe=a.checker.resolve()
zstd=shutil.which('zstd')
require(zstd and exe.is_file() and os.access(exe,os.X_OK),'missing zstd or local checker')
out=a.out.resolve()
out.mkdir(parents=True,exist_ok=False)
shutil.copyfile(here/'config.json',out/'config.json')
(out/'printed.txt').touch(exist_ok=False)
rec={'start':stamp(),'checker_binary_sha256':sha(exe),'zstd_binary_sha256':sha(Path(zstd)),
     'proof_sha256':sha(proof),'config_sha256':sha(out/'config.json'),'sha256sums':sha(here/'SHA256SUMS')}
def save():
    (out/'receipt.json').write_text(json.dumps(rec,indent=2)+'\n')
save()
report('Checking exported proof terms with '+str(exe))
with (out/'checker.log').open('xb') as log:
    unzip=subprocess.Popen([zstd,'-qdc',proof],stdout=subprocess.PIPE,stderr=log,cwd=out)
    proc=subprocess.Popen([exe,'config.json'],stdin=unzip.stdout,stdout=log,stderr=log,cwd=out)
    unzip.stdout.close()
    rec['checker_exit']=proc.wait()
    rec['unzip_exit']=unzip.wait()
rec['kernel_end']=stamp()
save()
require(rec['checker_exit']==rec['unzip_exit']==0,'failed decompression or type checking')
n=spec['checked']
require(n==104424,'declaration total')
require((out/'checker.log').read_text().strip()==f'Checked {n} declarations with no errors','unexpected checker result')
printed=(out/'printed.txt').read_text()
require(all(name in printed for name in config['pp_declars']+config['permitted_axioms']),'missing declarations in output')
require(rec['checker_binary_sha256']==sha(exe) and rec['config_sha256']==sha(out/'config.json')==manifest['config.json'],'binary or configuration changed')
report('PASS Rust checker, '+str(n)+' declarations')
report('Checking the proposition independently of the type-checking pass')
terms=runpy.run_path(str(here/'terms.py'))
require(not terms['ALIASES'],'renaming disabled')
expected=terms['compute'](here/'literal.ndjson.zst')
actual=terms['compute'](proof)
controls=['Erdos364.expected','Erdos364.one_step_control','Erdos364.nonstrict_control']
require(all(expected[x][0]=='def' and expected[x][2] for x in controls),'bad reference')
require(len({expected[x][2] for x in controls})==3 and expected[controls[0]][2]==correct,'control fingerprints')
require(actual[target][1]==correct,'statement mismatch')
require(len(actual)-int(terms['STEP'] in actual)==n,'declaration count')
require({x for x,row in actual.items() if row[0]=='axiom'}==allowed,'unaccepted axiom')
require(all(actual[x][0]=='thm' and actual[x][2] for x in [target,deep,'Gap364.apply_forms','Gap364.finish','Gap364.log_bound']),'proof missing')
shared=expected.keys() & actual.keys()
require(len(shared)==17226 and len(expected)==17229 and {'Nat.Full','Nat.Powerful','Nat.nth','Nat.primeFactors','Real.rpow',
    'LT.lt','GT.gt','HSub.hSub','HPow.hPow','Nat.cast','Real.instPow'}<=shared,'missing definitions')
require(all(expected[x]==actual[x] for x in shared),'shared declaration mismatch')
require(sha(proof)==rec['proof_sha256']==manifest[proof.name],'proof bytes changed')
rec.update(finish=stamp(),checked=n,target=target,axioms=sorted(allowed),type_sha256=correct,
           common_declarations=len(shared),controls={x:expected[x][2] for x in controls},
           kernel_log_sha256=sha(out/'checker.log'),printed_sha256=sha(out/'printed.txt'),verdict='PASS')
save()
report('PASS literal statement and '+str(len(shared))+' common declarations, both negative controls distinct')
report('PASS '+target+' with '+', '.join(sorted(allowed)))
