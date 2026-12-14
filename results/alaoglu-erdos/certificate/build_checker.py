"""Build the pinned Nanoda from bundled source and Cargo.lock dependencies offline."""
import argparse,hashlib,io,json,os,shutil,subprocess,tarfile,tomllib
from pathlib import Path
os.umask(0o077)
root=Path(__file__).resolve().parent
p=argparse.ArgumentParser()
p.add_argument('--build',type=Path,required=True,help='New directory for unpacked source, compiler files and logs')
args=p.parse_args()
out=args.build.resolve()
out.mkdir(parents=True,exist_ok=False)
def check(ok,msg):
    if not ok:raise ValueError(msg)
def sha(data):return hashlib.sha256(data).hexdigest()
def unpack(data,dest,top):
    files={}
    with tarfile.open(fileobj=io.BytesIO(data),mode='r:gz') as tar:
        for f in tar:
            parent,*parts=f.name.split('/')
            check(parent==top and '..' not in parts,f.name)
            if f.isdir():continue
            check(f.isreg() and all(k and k!='.' and '\\' not in k for k in parts),f.name)
            rel='/'.join(parts)
            fp=dest/rel
            check(fp.resolve().is_relative_to(dest) and not fp.exists(),f.name)
            raw=tar.extractfile(f).read()
            fp.parent.mkdir(parents=True,exist_ok=True)
            fp.write_bytes(raw)
            if f.mode&0o111:fp.chmod(0o700)
            files[rel]=sha(raw)
    return files
src=(root/'nanoda_lib.tar.gz').read_bytes()
check(sha(src)=='beaea6ee34af53036ac46e87fd8cb1d8040cce8520ff1a958a85e5b09d94391b','checker source digest')
checkout=out/'nanoda'
unpack(src,checkout,'nanoda_lib-7aa17cf6d5aca6a298db935f5a317076db2d1e25')
dep=out/'vendor'
packages=tomllib.loads((checkout/'Cargo.lock').read_text())['package']
pins={}
for x in packages:
    if 'checksum' in x:
        check(x['source']=='registry+https://github.com/rust-lang/crates.io-index','unexpected source')
        pins[x['name']+'-'+x['version']]=x['checksum']
check(len(pins)==28,'unexpected number of locked crates')
with tarfile.open(root/'crates.tar','r:') as tar:
    check(sorted(tar.getnames())==sorted(n+'.crate' for n in pins),'unexpected crate names')
    for name,h in sorted(pins.items()):
        f=tar.getmember(name+'.crate')
        check(f.isreg(),name)
        raw=tar.extractfile(f).read()
        check(sha(raw)==h,name)
        files=unpack(raw,dep/name,name)
        (dep/name/'.cargo-checksum.json').write_text(json.dumps({'package':h,'files':files},sort_keys=True))
print('Verified Nanoda source and all 28 locked Cargo packages.',flush=True)
cargo=shutil.which('cargo')
check(cargo,'Cargo required')
env=os.environ.copy()
env.update(CARGO_HOME=str(out/'cache'),CARGO_TARGET_DIR=str(out/'target'),CARGO_TERM_COLOR='never',
           CARGO_NET_OFFLINE='true',CARGO_INCREMENTAL='0',TMPDIR=str(out/'tmp'),CLANG_MODULE_CACHE_PATH=str(out/'tmp/modules'))
(out/'tmp').mkdir()
cmd=[cargo,'build','--frozen','--offline','--release','--bin','nanoda_bin','-j1',
     '--config','source.crates-io.replace-with="local-pin"',
     '--config','source.local-pin.directory='+json.dumps(str(dep))]
with (out/'build.log').open('xb') as lg:
    for call in ([cargo,'--version'],['rustc','--version'],cmd):
        subprocess.run(call,cwd=checkout,env=env,stdout=lg,stderr=subprocess.STDOUT,check=True)
bin=out/'target/release/nanoda_bin'
check(bin.is_file() and os.access(bin,os.X_OK),'checker executable')
print('PASS fresh offline Rust build',sha(bin.read_bytes()),bin,flush=True)
