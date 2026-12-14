"""Export the type dependencies of the original target after original.py compare.

Requires FC, LEAN33 and EXPORT33 as for the native build. Use a fresh directory.
"""
import argparse
import json
import os
from pathlib import Path
import runpy
from types import SimpleNamespace

here = Path(__file__).resolve().parent
o = SimpleNamespace(**runpy.run_path(str(here / "original.py")))
p = argparse.ArgumentParser(description=__doc__)
p.add_argument("--upstream", type=Path, required=True)
p.add_argument("output", type=Path)
a = p.parse_args()
out, up = a.output.resolve(), a.upstream.resolve()
repo = here.parents[2]
o.require(Path.cwd() == repo and any((repo / d).resolve() in out.parents
          for d in ("build",)), "use a local build directory")
lean = Path(os.environ["LEAN33"]).resolve()
fc = Path(os.environ["FC"]).resolve()
expo = Path(os.environ["EXPORT33"]).resolve()
pin = "15f6055e299ad5b89345e533cc2192f4cc00f659"
export = expo / "Export.lean"
probe = here / "Statement.lean"
pins = o.read(up / "pins.json")
o.require(pins["commit"] == o.PIN and pins["root"] == o.ROOT and
          pins["source_sha256"][o.file_name(o.ROOT)] == o.TARGET and
          o.sha(lean) == pins["compiler_sha256"] and
          "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in pins["toolchain"], "version")
o.require(o.git(expo, "rev-parse", "HEAD").decode().strip() == pin and
          o.git(expo, "show", pin + ":Export.lean") == export.read_bytes(), "exporter")
jobs = [o.read(d / "done.json") for d in sorted((up / "jobs").iterdir())]
cmp = [j for j in jobs if j["exit"] == 0 and j["stage"] == "compare"][-1]
src = up / "src"
objs = up / "lib/lean"
for name in pins["order"]:
    nm = o.file_name(name)
    obj = (objs / nm).with_suffix(".olean")
    o.require(o.sha(src / nm) == pins["source_sha256"][nm] and
              o.outputs(obj) == cmp["results"][name]["hashes"], "mismatched upstream " + nm)
packages = []
for q in o.read(repo / "tarski/upstream/fc-manifest.json")["packages"]:
    pkg = fc / ".lake/packages" / q["name"]
    o.require(o.git(pkg, "rev-parse", "HEAD").decode().strip() ==
              q["rev"] == pins["dependencies"][q["name"]], "package pin")
    packages.append(pkg / ".lake/build/lib/lean")
out.mkdir()
(out / "tmp").mkdir()
env = dict(LEAN_PATH=os.pathsep.join(map(str, [out, objs, *packages])),
           LEAN_SYSROOT=str(lean.parent.parent), LEAN_NUM_THREADS="2",
           HOME=str(out), TMPDIR=str(out / "tmp"), LANG="en_US.UTF-8",
           PATH=str(lean.parent) + os.pathsep + os.environ["PATH"])


def run(name, cmd, inputs, product=None):
    plan = dict(purpose="Project the actual FC type and its dependencies, " + name,
                cmd=list(map(str, [lean, "-j2", *cmd])), env=env, upstream=cmp["id"],
                inputs={str(f): o.sha(f) for f in [Path(__file__).resolve(), lean, *inputs]},
                output=str(product) if product else "log")
    return o.task(out, name, product, plan, env)


obj = out / "Export.olean"
compiler = run("compile", ["-R", expo, "-o", obj, export], [export], obj)
proj = run("statement", ["--run", probe], [probe, obj, up / "pins.json",
           up / "jobs" / cmp["id"] / "done.json"])
log = Path(proj["log"])
with log.open("rb") as f:
    o.require(json.loads(next(f))["meta"]["lean"]["githash"] ==
              "819816b2e0a3bf405af45ae5c7af2491d8f5bee6", "unexpected header")
    f.seek(-256, 2)
    typ = json.loads(f.read().splitlines()[-1])["statementType"]
res = dict(original=o.TARGET, source_commit=o.PIN, toolchain=pins["toolchain"],
           checked_upstream_modules=len(pins["order"]), upstream_id=cmp["id"],
           exporter_commit=pin, exporter_sha256=o.sha(export), script=o.sha(Path(__file__)),
           probe=o.sha(probe), compiler_id=compiler["id"], projection_id=proj["id"],
           projection_sha256=proj["log_sha256"], projection=str(log.relative_to(out)),
           size=log.stat().st_size, type_index=typ)
o.write(out / "projection.json", res)
print(json.dumps(res, indent=2))
