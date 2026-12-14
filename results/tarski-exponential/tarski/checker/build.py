"""Build Nanoda from the public GitHub archive and an offline Cargo registry.

Usage: python3 -IB build.py SOURCE.tar.gz REGISTRY NEW_OUTPUT
REGISTRY points to the local registry/ parent of cache/ and index/.
Python 3.11+, an installed Rust toolchain managed by rustup and a C linker.
"""
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tarfile
import tomllib

REV = "7aa17cf6d5aca6a298db935f5a317076db2d1e25"
TREE = "cf94c44954e71bc4085c49337491d23f49513b08"
TAR = "beaea6ee34af53036ac46e87fd8cb1d8040cce8520ff1a958a85e5b09d94391b"
archive,registry,out = [Path(q).resolve() for q in sys.argv[1:]]
source = out / ("nanoda_lib-" + REV)
cargo = out / "cargo"

def digest(f):
    with f.open("rb") as s:
        return hashlib.file_digest(s,"sha256").hexdigest()

def require(p,msg):
    if not p:
        raise ValueError(msg)

def obj(kind,data):
    return hashlib.sha1(kind+b" "+str(len(data)).encode()+b"\0"+data).digest()

def tree(directory):
    data = bytearray()
    for p in sorted(directory.iterdir(),key=lambda p:p.name+("/" if p.is_dir() else "")):
        if p.is_dir():
            mode,sha = b"40000", tree(p)
        else:
            mode = b"100755" if p.stat().st_mode & 0o111 else b"100644"
            sha = obj(b"blob",p.read_bytes())
        data.extend(mode+b" "+p.name.encode()+b"\0"+sha)
    return obj(b"tree",bytes(data))

require(digest(archive)==TAR,"source archive mismatch")
out.mkdir()
with tarfile.open(archive,"r:gz") as tf:
    for member in tf.getmembers():
        path=out / member.name
        require((member.isdir() or member.isreg()) and path.resolve().is_relative_to(source),
                "unexpected archive member")
        if member.isdir():
            path.mkdir(parents=True,exist_ok=True)
        else:
            with tf.extractfile(member) as f, path.open("xb") as g:
                shutil.copyfileobj(f,g)
            path.chmod(0o755 if member.mode & 0o111 else 0o644)
require(tree(source).hex()==TREE,"Git tree mismatch")
print("Git tree",TREE,flush=True)

lock=source/"Cargo.lock"
l=tomllib.loads(lock.read_text())
crates={}
registries=set()
for pkg in l["package"]:
    if pkg["name"]=="nanoda_lib":
        continue
    require(pkg.get("source")=="registry+https://github.com/rust-lang/crates.io-index",
            "non-registry dependency")
    name=pkg["name"]+"-"+pkg["version"]+".crate"
    files=[p for p in (registry/"cache").glob("*/"+name) if digest(p)==pkg["checksum"]]
    require(files,"missing a verified "+name)
    crate=files[0]
    reg=crate.parent.name
    registries.add(reg)
    dest=cargo/"registry/cache"/reg/name
    dest.parent.mkdir(parents=True,exist_ok=True)
    shutil.copyfile(crate,dest)
    crates[name]=digest(dest)
    require(crates[name]==pkg["checksum"],"copied crate mismatch")
for reg in registries:
    shutil.copytree(registry/"index"/reg,cargo/"registry/index"/reg)
print("Verified locked crate archives",len(crates),flush=True)

def rust(binary):
    return Path(subprocess.check_output(["rustup","which",binary],text=True).strip()).resolve()
def version(binary):
    return subprocess.check_output([binary,"--version","--verbose"],text=True).strip()
rustc=rust("rustc")
cc=rust("cargo")
cmd=[str(cc),"build","--release","--locked","--frozen","--offline","-j","2","--bin","nanoda_bin"]
temp=out/"tmp"
temp.mkdir()
home=out/"home"
home.mkdir()
env={"HOME":str(home),"CARGO_HOME":str(cargo),"CARGO_NET_OFFLINE":"true",
     "CARGO_TARGET_DIR":str(out/"target"),"TMPDIR":str(temp),"LANG":"en_US.UTF-8",
     "RUSTC":str(rustc),"PATH":str(cc.parent)+os.pathsep+os.defpath}
details=dict(archive=TAR,revision=REV,tree=TREE,lock=digest(lock),crates=crates,
             rustc=version(rustc),cargo=version(cc),command=["cargo",*cmd[1:]],
             compiler_sha256=digest(rustc),cargo_sha256=digest(cc))
(out/"inputs.json").write_text(json.dumps(details,indent=2)+"\n")
subprocess.run(cmd,cwd=source,env=env,check=True)
binary=out/"target/release/nanoda_bin"
require(tree(source).hex()==TREE,"changed source")
print("nanoda_bin",digest(binary))

