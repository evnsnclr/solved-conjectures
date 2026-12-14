"""Audit the origins in modules.tsv against the application and upstream Git trees.

This checks local files after Lean's inventory is written. It cannot establish
how the prebuilt Mathlib objects were produced. No compilation or network use.
"""
import argparse
from collections import Counter
import datetime
import hashlib
import json
import os
from pathlib import Path
import sys
import uuid

if not __debug__:
    sys.exit("Assertions required")


def sha(p):
    with p.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def blob(p):
    data = p.read_bytes()
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def read(p):
    return json.loads(p.read_bytes())


def save(p, data):
    with p.open("x") as f:
        json.dump(data, f, indent=2, sort_keys=True)
        f.write("\n")


def now():
    return datetime.datetime.now(datetime.timezone.utc).isoformat()


def tree(name, rev):
    t = read(trees / ("tree-" + name + ".json"))
    # GitHub's broad OpenAI listing was truncated. Use only its lean/OAI
    # entry and follow the specific subtrees to the complete leaf listing.
    assert t["sha"] == rev and (name == "openai" or not t["truncated"])
    return {e["path"]: e["sha"] for e in t["tree"]}


parser = argparse.ArgumentParser(description=__doc__)
for flag in ("build", "kernel", "trees", "out"):
    parser.add_argument("--" + flag, required=True, type=Path)
args = parser.parse_args()
root = Path(__file__).resolve().parents[2]
prior = root / "results/ramanujan-oeis-a000705/lean"
build, kernel, trees, out = [p.resolve() for p in (args.build, args.kernel, args.trees, args.out)]
assert out.is_relative_to(root)
out.mkdir(parents=True)
manifest = build / "build.json"
modules = kernel / "modules.tsv"
assert "kernel_start empty=0 trust=0 " in (kernel / "native.log").read_text()
b = read(manifest)
plan = dict(id=uuid.uuid4().hex, purpose="Check dependency origins and Git blobs",
            start=now(), cmd=sys.orig_argv, cwd=os.getcwd(), output=str(out), pid=os.getpid(),
            build=sha(manifest), module_paths=sha(modules), runner=sha(Path(__file__)),
            metadata={p.name: sha(p) for p in sorted(trees.glob("tree-*.json"))})
save(out / "start.json", plan)
print(plan["id"], plan["start"], flush=True)
revs = {p["name"]: p["rev"] for p in read(prior / "lake-manifest.json")["packages"]}
sources = {n: tree(n, revs[n]) for n in ("mathlib", "aesop", "batteries")}
selected = read(prior / "selected.json")
t = tree("openai", selected["revision"])
t = tree("oai", t["lean/OAI"])
t = tree("number", t["NumberTheory"])
t = tree("transcendence", t["Transcendence"])
for n, data in selected["modules"].items():
    f = n.replace(".", "/") + ".lean"
    assert t[f.removeprefix("OAI/NumberTheory/Transcendence/")] == data["git"] == blob(prior / f), f
assert len(selected["modules"]) == 800
ml = Path(b["mathlib"])
app = build / "application"
graph = Path(b["graph"])
runtime = Path(b["lean"]).resolve().parents[1] / "lib/lean"
lib = Path(".lake/build/lib/lean")
packages = {"mathlib": ml, **{n: ml / ".lake/packages" / n for n in ("aesop", "batteries")}}
paths = {"application": app, "OpenAI": graph, "Lean": runtime,
         **{name: p / lib for name, p in packages.items()}}
counts = Counter()
files = {}
results = read(graph / "records/result.json")
assert sha(graph / "records/result.json") == b["graph_receipt"]
for line in modules.read_text().splitlines():
    name, path = line.split("\t")
    stem = name.replace(".", "/")
    obj = Path(path)
    group, = [key for key, d in paths.items() if d / (stem + ".olean") == obj]
    counts[group] += 1
    if group in packages:
        f = stem + ".lean"
        assert blob(packages[group] / f) == sources[group][f], f
    if group == "OpenAI":
        rec = graph / "records" / (name + ".json")
        assert sha(rec) == results["done"][name]
        record = read(rec)
        assert record["source"] == selected["modules"][name]["sha256"]
    for suffix in ("", ".private", ".server"):
        p = Path(path + suffix)
        if suffix and not p.exists():
            continue
        assert p.resolve().is_relative_to(paths[group].resolve())
        rel = str(p.relative_to(paths[group]))
        key = group + "/" + rel
        assert key not in files
        files[key] = sha(p)
        if group == "application":
            assert files[key] == b["objects"][rel]
        if group == "OpenAI":
            assert files[key] == record["artifacts"][p.name]
save(out / "objects.json", files)
assert sha(modules) == plan["module_paths"] and sha(manifest) == plan["build"]
summary = dict(id=plan["id"], start=plan["start"], end=now(), plan=sha(out / "start.json"),
               modules=counts, objects=len(files), digests=sha(out / "objects.json"),
               openai_sources=len(selected["modules"]),
               library_sources=sum(counts[n] for n in packages), verdict="PASS")
save(out / "pass.json", summary)
print(summary)
