"""Replay the private A000705 certificate from the frozen archive. No Lean required.

Use Python 3.11+, zstd, an installed Rust toolchain with Cargo and a linker.
All outputs go to a new directory. Cargo builds offline with a frozen lockfile.
"""
from pathlib import Path
import argparse,datetime,hashlib,json,os,shutil,subprocess,sys,tarfile
if sys.version_info<(3,11) or not __debug__:raise SystemExit('Use Python 3.11+ with assertions enabled.')
os.umask(0o077)
STEM='ramanujan-oeis-a000705-certificate'
ARCHIVE='2ce53c7663a1506ebf03f21dd4edd37471e3d98d2ea1c7a487082ff5ff67fb4a'
MANIFEST='487fd09d8c52e0009809fd0eef279aad115f5a04db939176cb3c254e0152b51c'
STREAMS={'proof':'db65887f62abdddb29f556cc40d13d35783f2b9be3ffa2c166e3f381582c5775',
         'reference':'da31877618238cbea9cb5f7550f647914cb37a0ece93cc92ab05540e977f9f3b'}
AXIOMS=['propext','Classical.choice','Quot.sound']
ROOT='OMA.S_oeis_a000705.main'
COUNT={'proof':134662,'reference':18743}
here=Path(__file__).resolve()
parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument('--out',type=Path,required=True,help='A new private output directory. Existing directories are refused.')
parser.add_argument('--archive',type=Path,default=here.with_name(STEM+'.tar'),help='Location of the certificate archive, by default next to this script.')
args=parser.parse_args()
out=args.out.resolve()
archive=args.archive.resolve()
base=out/STEM
def when():return datetime.datetime.now(datetime.timezone.utc).isoformat()
def say(*words):print(when(),*words,flush=True)
def sha(p):
    with Path(p).open('rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()
def require(condition,detail):
    if not condition:raise RuntimeError(detail)
def save(label,data):
    with (out/(label+'.json')).open('x') as f:json.dump(data,f,indent=2,sort_keys=True)
def read(f):return json.loads(f.read_bytes())
def validate(expected):
    for n,h in expected.items():require(sha(base/n)==h,'File differs from pinned manifest: '+n)
def unpack():
    base.mkdir()
    names=set()
    with tarfile.open(archive,'r|') as t:
        for item in t:
            path=Path(item.name)
            require(item.isreg() and len(path.parts)==2 and path.parts[0]==STEM,'Bad archive entry')
            require(path.name not in names and not path.name.startswith('.'),'Duplicate or hidden entry')
            names.add(path.name)
            with (base/path.name).open('xb') as f:shutil.copyfileobj(t.extractfile(item),f,length=2**20)
    sums=base/'SHA256SUMS'
    require(sha(sums)==MANIFEST,'Unexpected inner manifest')
    files={n:h for h,n in (row.split('  ',1) for row in sums.read_text().splitlines())}
    require(len(files)==33 and names==set(files)|{'SHA256SUMS'},'Bad member inventory')
    files['SHA256SUMS']=MANIFEST
    validate(files)
    require(all(files[k+'.ndjson.zst']==h for k,h in STREAMS.items()),'Wrong stream')
    return files
def step(label,*argv):
    cmd=[sys.executable,'-IB',*map(str,argv)]
    rec=dict(stage=label,command=cmd,cwd=str(base),start=when())
    save(label+'.start',rec)
    say('Starting',label)
    file=out/(label+'.log')
    with file.open('xb') as h:
        proc=subprocess.Popen(cmd,env=environment,cwd=base,stdout=h,stderr=h)
        rec.update(pid=proc.pid,status=proc.wait(),end=when())
    rec['log']=sha(file)
    save(label+'.end',rec)
    require(rec['status']==0,f'{label} failed. See {file}')
    steps[label]=sha(out/(label+'.end.json'))
def check_stream(which):
    dst=out/(which+'-check')
    step(which,'verify.py','--mode',which,'--out',dst,'--checker',binary)
    r=read(dst/'pass.json')
    require(r['checker_code']==r['reader_code']==0,'Unsuccessful decoder or kernel')
    require(r['verdict']=='PASS' and r['stage']=='Nanoda '+which,'Wrong verdict')
    require(r['declarations']==COUNT[which],'Unexpected declaration count')
    require(r['stream']==str(base/(which+'.ndjson.zst')) and r['binary']==str(binary),'Unexpected input location')
    expected={n:sha(base/n) for n in ['claims.py','verify.py',which+'.ndjson.zst']}
    expected.update({'nanoda_bin':binary_hash,'config.json':sha(dst/'config.json')})
    require(r['inputs']==expected,'Input hash mismatch')
    require(r['printed']==sha(dst/'printed.txt') and r['log']==sha(dst/'checker.log'),'Result hash mismatch')
    conf=read(dst/'config.json')
    require(conf['permitted_axioms']==AXIOMS and conf['unpermitted_axiom_hard_error'] and not conf['unsafe_permit_all_axioms'],'Unexpected trust policy')
    require(conf['unknown_pp_declar_hard_error'] and conf['print_axioms'] and conf['use_stdin'],'Missing output controls')
    mark='theorem '+ROOT+' :' if which=='proof' else 'def OMA.S_oeis_a000705.IsSHC '
    require(mark in (dst/'printed.txt').read_text(),'Original target missing in output')
    say('PASS',which,r['declarations'],'declarations')
    return sha(dst/'pass.json')

if out.exists():parser.error('Choose an unused path for --out.')
if not archive.is_file():parser.error('Archive missing. Use --archive to set its path.')
tools={n:shutil.which(n) for n in ['zstd','cargo','rustc']}
if not all(tools.values()):parser.error('Put zstd, cargo and rustc on PATH.')
out.mkdir(parents=True)
start=when()
save('plan',dict(start=start,argv=sys.argv,python=sys.executable,script=sha(here),archive=str(archive),
    expected=ARCHIVE,tools=tools,output=str(out),steps=['build','reference','proof','comparison']))
steps={}
try:
    require(sha(archive)==ARCHIVE,'The archive SHA-256 does not match this edition')
    files=unpack()
    say('PASS archive and all',len(files),'members')
    environment=dict(os.environ,CARGO_NET_OFFLINE='true',RUSTUP_NO_UPDATE_CHECK='1',PYTHONDONTWRITEBYTECODE='1')
    step('build','build_checker.py','--build',out/'checker')
    binary=out/'checker/target/release/nanoda_bin'
    binary_hash=sha(binary)
    say('PASS offline checker build',binary_hash)
    receipts={k:check_stream(k) for k in ['reference','proof']}
    step('comparison','verify.py','--mode','compare','--out',out/'comparison')
    path=out/'comparison/pass.json'
    m=read(path)
    require(m['stage']=='statement correspondence' and m['verdict']=='PASS','Comparison failed')
    require((m['proof_count'],m['reference_count'],m['common'],m['mismatches'])==(134662,18743,18711,0),'Declaration mismatch')
    require(m['theorem_types']['OMA.S_oeis_a000705.expected']==ROOT and ROOT in m['required'],'Missing exact root')
    require(m['hypotheses']=={'ExpectedH1':'OMA.R_oeis_a000705_R1.H1','ExpectedH2':'OMA.R_oeis_a000705_R1.H2'},'Wrong R1 hypotheses')
    require(m['axioms']==AXIOMS and 'OMA.oeisH2' in m['required'],'Wrong axioms or missing H2')
    require(len(m['theorem_types'])==21 and len(m['controls'])==9 and len(m['compared_definitions'])==11,'Incomplete tests')
    require(m['inputs']=={n:files[n] for n in ['verify.py','claims.py','terms.py','proof.ndjson.zst','reference.ndjson.zst']},'Wrong comparison inputs')
    receipts['comparison']=sha(path)
    require(sha(binary)==binary_hash and sha(archive)==ARCHIVE,'Input changed during replay')
    validate(files)
    save('pass',dict(start=start,end=when(),verdict='PASS',archive=ARCHIVE,checker=binary_hash,root=ROOT,axioms=AXIOMS,
         declarations=COUNT,shared=m['common'],differences=m['mismatches'],receipts=receipts,steps=steps,plan=sha(out/'plan.json')))
    say('PASS',ROOT,'with 21 theorem types, 11 definitions, 9 controls and 0 differences across 18,711 shared declarations.')
    print('Evidence:',out/'pass.json')
except BaseException as e:
    save('failure',dict(start=start,end=when(),error=str(e),steps=steps))
    raise
