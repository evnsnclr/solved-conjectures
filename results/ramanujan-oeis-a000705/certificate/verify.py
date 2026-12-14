"""Replay a Lean 4 export in Nanoda and compare with a separate Mathlib reference.
The --compare mode checks correspondence only. It never runs a proof checker."""
from pathlib import Path as P
import argparse,datetime,hashlib,json,os,subprocess as sp,re,sys,importlib.util
if not __debug__:raise SystemExit('Use Python with assertions enabled')
os.umask(0o077)
here=P(__file__).resolve().parent
spec=importlib.util.spec_from_file_location('terms',here/'terms.py')
terms=importlib.util.module_from_spec(spec);spec.loader.exec_module(terms)
sha=terms.digest
# Adapted from the private Alaoglu–Erdős verification runner.
spec=importlib.util.spec_from_file_location('claims',here/'claims.py')
c=importlib.util.module_from_spec(spec);spec.loader.exec_module(c)
ax,types,required=c.ax,c.types,c.required
def now():return datetime.datetime.now(datetime.timezone.utc).isoformat()
def dump(p,data):
    with p.open('x') as h:json.dump(data,h,indent=2);h.write('\n')
def replay(which,checker,out):
    arc=here/(which+'.ndjson.zst')
    targets=required if which=='proof' else types
    cfg=dict(use_stdin=True,permitted_axioms=ax,unpermitted_axiom_hard_error=True,
       unsafe_permit_all_axioms=False,num_threads=2,stack_size_bytes=268435456,
       nat_extension=True,string_extension=True,pp_declars=targets,
       pp_output_path='printed.txt',unknown_pp_declar_hard_error=True,print_axioms=True,
       print_success_message=True,pp_options=dict(proofs=False,notation=False,width=120))
    dump(out/'config.json',cfg)
    inputs=[P(__file__).resolve(),here/'claims.py',out/'config.json',checker,arc]
    r=dict(stage='Nanoda '+which,started=now(),inputs={p.name:sha(p) for p in inputs},cwd=str(out),
           binary=str(checker),stream=str(arc))
    dump(out/'start.json',r)
    print('Replaying',which,r,flush=True)
    (out/'printed.txt').touch(exist_ok=False)
    with (out/'checker.log').open('xb') as f:
        reader=sp.Popen(['zstd','-qdc',arc],stdout=sp.PIPE,stderr=f,cwd=out)
        kernel=sp.Popen([checker,'config.json'],stdin=reader.stdout,stdout=f,stderr=f,cwd=out)
        reader.stdout.close()
        r.update(checker_code=kernel.wait(),reader_code=reader.wait(),end=now())
    dump(out/'process.json',r)
    msg=(out/'checker.log').read_text()
    print(msg[-1200:],flush=True)
    assert r['checker_code']==r['reader_code']==0
    m=re.fullmatch(r'Checked (\d+) declarations with no errors\s*',msg)
    assert m,msg[-1200:]
    printed=(out/'printed.txt').read_text()
    for name in targets+ax:assert name in printed,name
    assert all(sha(p)==r['inputs'][p.name] for p in inputs)
    r.update(verdict='PASS',declarations=int(m[1]),printed=sha(out/'printed.txt'),log=sha(out/'checker.log'))
    dump(out/'pass.json',r)
    print('PASS Nanoda',which,r['declarations'],flush=True)
def compare(out):
    inputs=[P(__file__).resolve(),here/'claims.py',here/'terms.py',here/'reference.ndjson.zst',here/'proof.ndjson.zst']
    r=dict(stage='statement correspondence',started=now(),inputs={p.name:sha(p) for p in inputs})
    dump(out/'start.json',r)
    ref=terms.compute(inputs[-2]);proof=terms.compute(inputs[-1])
    for n in required:assert proof[n][0]=='thm' and proof[n][2] is not None,n
    for n in types:assert ref[n][0]=='def' and ref[n][2] is not None,n
    for ds in (ref,proof):
        assert {n for n,z in ds.items() if z[0]=='axiom'}==set(ax)
        assert all(not n.startswith(('ComparatorChallenges.','FormalConjectures.')) for n in ds)
    assert not (set(types)-set(c.definitions)).intersection(proof)
    assert not set(c.required).intersection(ref)
    assert not any(n.startswith(('Reference.','DeepReference.','Expected.','OMA.S_mo_281938.',
        'OMA.R_mo_281938_','OMAStatements.','OMAReductions.')) for n in proof)
    assert not any(n.startswith(('OAI.','OMA.R_')) for n in ref)
    for prop,name in c.statements.items():
        assert ref[prop][2]==proof[name][1],(prop,name,'theorem type changed')
    for prop,name in c.hypotheses.items():
        assert proof[name][0]=='def' and ref[prop][2]==proof[name][2],(prop,name,'hypothesis changed')
    assert proof[c.deep_ns+'.H1'][2]==ref['DeepReference.four'][2]
    for n in c.definitions:
        assert ref[n]==proof[n],(n,'definition changed')
    assert len({ref[n][2] for n in (c.pred,'OEIS705.Member','OEIS705.Largest')})==3
    for bad,correct in c.controls.items():
        assert ref[bad][2]!=ref[correct][2],(bad,'negative control did not differ')
    common=set(ref).intersection(proof)
    anchors=['Nat.Prime','Real.rpow','HPow.hPow','Nat.cast','Rat.cast','Int.cast','Complex.exp',
        'LinearIndependent','Transcendental','Exists','Ne','Eq','Nat.divisors','Finset.card',
        'Finset.prod','Nat.nth','Set.Infinite','ExistsUnique']+c.definitions+ax
    for n in anchors:assert n in common,n
    mismatches=[n for n in common if ref[n]!=proof[n]]
    assert not mismatches,(len(mismatches),mismatches[:10])
    assert all(sha(p)==r['inputs'][p.name] for p in inputs)
    r.update(end=now(),verdict='PASS',proof_count=len(proof),reference_count=len(ref),
             common=len(common),mismatches=0,axioms=ax,anchors=anchors,
             statement_fingerprints={n:ref[n][2] for n in types},required=required,
             theorem_types=c.statements,hypotheses=c.hypotheses,controls=c.controls,
             compared_definitions=c.definitions)
    dump(out/'pass.json',r)
    print('PASS correspondence',r,flush=True)
if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--out',type=P,required=True,help='fresh output directory')
    p.add_argument('--checker',type=P)
    p.add_argument('--mode',choices=['reference','proof','compare'],default='proof')
    a=p.parse_args()
    out=a.out.resolve();out.mkdir(parents=True,exist_ok=False)
    if a.mode=='compare':compare(out)
    else:
        assert a.checker is not None
        replay(a.mode,a.checker.resolve(),out)
