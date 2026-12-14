"""Source build for the standalone proof or the pinned Formal Conjectures target.

Supply the absolute LEAN compiler and a matching LEAN_PATH with Mathlib.
Every run uses a fresh work directory. A matching successful module may be
inherited from a completed --parent run. No Lake updates or cache writes.
"""
import argparse
import concurrent.futures as futures
import datetime
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import time

HERE = Path(__file__).resolve().parent / "lean"
LIB = HERE.parents[2] / "lean"
PIN = "0a7d702ba75db81ba09de7600adeefcd637588c1"
FC = "FormalConjectures.Wikipedia.ErdosUlamProblem"
IMPORT = re.compile(r"^(?:(?:public|meta|private|all) +)*import +(?:all +)?(\S+)", re.M)


def require(test, why):
    if not test:
        raise ValueError(why)


def stamp():
    return datetime.datetime.now(datetime.timezone.utc).isoformat()


def digest(data):
    return hashlib.sha256(data).hexdigest()


def sha(path):
    with Path(path).open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def read(file):
    return json.loads(file.read_text())


def save(path, data):
    with path.open("x", encoding="utf-8") as f:
        json.dump(data, f, sort_keys=True, indent=2)
        f.write("\n")


def rel(module, ext):
    return Path(module.replace(".", "/") + "." + ext)


def sources(pinned):
    code = {}
    for src, manifest in [(LIB, LIB / "closure.json"), (HERE / "extra", HERE / "extra.json")]:
        data = read(manifest)
        require(data["pin"] == PIN, "OpenAI pin mismatch")
        for m, row in data["modules"].items():
            b = (src / rel(m, "lean")).read_bytes()
            blob = hashlib.sha1(b"blob " + str(len(b)).encode() + b"\0" + b).hexdigest()
            require(m not in code and blob == row["git"] and digest(b) == row["sha256"], m)
            code[m] = b.decode()
            require(set(IMPORT.findall(code[m])) == set(row["imports"]), "imports " + m)
    require(len(code) == 659, "incomplete source inventory")
    for m in (["Ulam", "Reference", "Official"] if pinned else ["Ulam", "Reference", "Standalone"]):
        code[m] = (HERE / rel(m, "lean")).read_text()
    if pinned:
        patch = read(HERE / "backport.json")
        for m in code:
            for old, new in patch["imports"].items():
                code[m] = code[m].replace("import " + old + "\n", "import " + new + "\n")
            for old, new in patch["renames"].items():
                code[m] = re.sub(r"(?<![\w'])" + re.escape(old) + r"(?![\w'])", new, code[m])
        for m, entries in patch["edits"].items():
            for old, new, count in entries:
                require(code[m].count(old) == count and count > 0, "edit mismatch " + m + " " + old)
                code[m] = code[m].replace(old, new)
    return code


def inspect(run):
    plan, start, end = [read(run / (k + ".json")) for k in ("plan", "start", "end")]
    require(plan["id"] == start["id"] == end["id"] == run.name, "run id")
    require(start["plan"] == sha(run / "plan.json") and
            end["start"] == sha(run / "start.json"), "run chain")
    for f, h in end["records"].items():
        require(sha(run / f) == h, f)
    for m, row in end["done"].items():
        for f, h in row["objects"].items():
            require(sha(run / "lib" / f) == h, f)
        require(plan["source"][m] == row["source"], "source " + m)
    for m, h in plan["source"].items():
        require(sha(run / "src" / rel(m, "lean")) == h, m)
    print(run.name, "successful", len(end["done"]), "failed", len(end["failed"]),
          "blocked", len(end["blocked"]), "inherited", end["inherited"], flush=True)
    return plan, end


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("run", type=Path)
    parser.add_argument("--pinned", action="store_true")
    parser.add_argument("--parent", type=Path)
    parser.add_argument("--inspect", action="store_true")
    parser.add_argument("--jobs", type=int, default=2)
    args = parser.parse_args()
    run = args.run.resolve()
    if args.inspect:
        inspect(run)
        return
    require(1 <= args.jobs <= 8, "jobs")
    require(shutil.disk_usage(HERE).free > 4 * 1024**3, "low disk space")
    lean = Path(os.environ["LEAN"]).resolve()
    version = subprocess.check_output([lean, "--version"], text=True).strip()
    require(("version 4.33.1," if args.pinned else "version 4.34.1,") in version, version)
    paths = [Path(d).resolve() for d in os.environ["LEAN_PATH"].split(os.pathsep) if d]
    require(all(not (d / "OAI").exists() and not (d / "Ulam.olean").exists() for d in paths),
            "remove existing OAI and Ulam libraries from LEAN_PATH")
    anchors = ["Mathlib"] + ([FC, "FormalConjecturesUtil"] if args.pinned else [])
    external = {m: sha(next(d / rel(m, "olean") for d in paths if (d / rel(m, "olean")).is_file()))
                for m in anchors}
    scope = dict(lean=str(lean), compiler=sha(lean), version=version,
                 paths=list(map(str, paths)), external=external, pinned=args.pinned)
    code = sources(args.pinned)
    inputs = {m: digest(s.encode()) for m, s in code.items()}
    deps = {m: {n for n in IMPORT.findall(s) if n in code or n.startswith("OAI.")}
            for m, s in code.items()}
    require(all(d <= code.keys() for d in deps.values()), "missing module")
    done, failed, running = {}, [], {}
    parent_info = None
    if args.parent:
        prev = args.parent.resolve()
        old, end = inspect(prev)
        require(old["scope"] == scope, "different compiler or project")
        parent_info = dict(path=str(prev), receipt=sha(prev / "end.json"))
        left = {m for m, row in end["done"].items() if inputs.get(m) == row["source"]}
        while left:
            ready = {m for m in left if deps[m] <= done.keys()}
            if not ready:
                break
            for m in ready:
                done[m] = end["done"][m]
            left -= ready
        for m in end["failed"]:
            require(inputs[m] != old["source"][m] or not deps[m] <= done.keys(),
                    "reconcile and correct unchanged failure before retry " + m)
    inherited = len(done)
    run.mkdir(parents=True)
    src, lib, logs = (run / k for k in ("src", "lib", "records"))
    for p in (src, lib, logs):
        p.mkdir()
    cmds = {}
    for m, s in code.items():
        f = src / rel(m, "lean")
        f.parent.mkdir(parents=True, exist_ok=True)
        f.write_text(s)
        obj = lib / rel(m, "olean")
        obj.parent.mkdir(parents=True, exist_ok=True)
        if m in done:
            for name in done[m]["objects"]:
                (lib / name).symlink_to((prev / "lib" / name).resolve())
        else:
            cmds[m] = [str(lean), "-j1", "-DautoImplicit=false", "-R", str(src),
                       "-o", str(obj), str(f)]
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [lib, *paths])),
               LEAN_SYSROOT=str(lean.parent.parent), LEAN_NUM_THREADS="1",
               HOME=str(run), TMPDIR=str(run), XDG_CACHE_HOME=str(run))
    save(run / "plan.json", dict(id=run.name, purpose="Verify the Erdős–Ulam disproof from source",
         cwd=str(src), driver=sha(__file__), invocation=sys.argv, jobs=args.jobs, parent=parent_info,
         scope=scope, source=inputs, commands=cmds, logs=str(logs), output=str(lib), pin=PIN,
         load=os.getloadavg(), free_bytes=shutil.disk_usage(run).free, cpus=os.cpu_count()))
    save(run / "start.json", dict(id=run.name, utc=stamp(), plan=sha(run / "plan.json"), pid=os.getpid()))
    print("Started", run.name, version, len(cmds), "to build", flush=True)

    def build(m):
        log = logs / (m + ".log")
        begin, finish = (logs / (m + k + ".json") for k in (".start", ".end"))
        save(begin, dict(id=run.name, module=m, utc=stamp(), run=sha(run / "start.json"),
                         source=inputs[m], parents={d: done[d]["receipt"] for d in deps[m]}))
        before = time.monotonic()
        with log.open("xb") as f:
            code = subprocess.run(cmds[m], cwd=src, env=env, stdout=f, stderr=subprocess.STDOUT).returncode
        txt = log.read_text()
        obj = lib / rel(m, "olean")
        files = {str(k.relative_to(lib)): sha(k) for k in obj.parent.glob(obj.stem + ".*")
                 if k.name.startswith(obj.stem + ".olean") or k.name.startswith(obj.stem + ".ir")}
        ok = code == 0 and obj.is_file() and "sorryAx" not in txt and "uses `sorry`" not in txt
        if m in ("Official", "Standalone"):
            ok = ok and "'OMA.disproof' depends on axioms: [propext, Classical.choice, Quot.sound]" in txt
        elapsed = round(time.monotonic() - before, 2)
        save(finish, dict(id=run.name, module=m, utc=stamp(), start=sha(begin), exit=code,
                         ok=ok, seconds=elapsed, log=sha(log), objects=files))
        return ok, dict(run=run.name, receipt=sha(finish), source=inputs[m], objects=files), elapsed

    pending = set(cmds)
    with futures.ThreadPoolExecutor(max_workers=args.jobs) as pool:
        while pending or running:
            require(shutil.disk_usage(run).free > 2 * 1024**3, "low disk space")
            ready = sorted(m for m in pending if deps[m] <= done.keys())
            for m in ready[:args.jobs - len(running)]:
                pending.remove(m)
                running[pool.submit(build, m)] = m
            if not running:
                break
            for task in futures.wait(running, return_when=futures.FIRST_COMPLETED).done:
                m = running.pop(task)
                ok, row, seconds = task.result()
                if ok:
                    done[m] = row
                else:
                    failed.append(m)
                if not ok or len(done) % 25 == 0 or not m.startswith("OAI."):
                    print(stamp(), len(done), "/", len(code), "ok" if ok else "FAIL", m, seconds, flush=True)
    records = {str(f.relative_to(run)): sha(f) for f in logs.iterdir()}
    save(run / "end.json", dict(id=run.name, utc=stamp(), start=sha(run / "start.json"),
         done=done, inherited=inherited, records=records, failed=sorted(failed), blocked=sorted(pending)))
    inspect(run)
    return int(bool(failed or pending))


if __name__ == "__main__":
    os.umask(0o077)
    sys.exit(main())
