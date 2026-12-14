"""Replay or export a theorem in an existing LEAN_PATH. See README.md."""
import datetime
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import traceback

ROOT = Path(__file__).resolve().parents[2]
SOURCES = Path(__file__).resolve().parent / "lean"
SCRIPTS = ROOT / "scripts"
TARGET = "OMA.disproof"
PREFIX = "ErdosUlamProblem."
REFS = [PREFIX + tail for tail in ("expected", "opposite", "squared", "expanded")]
FORMS = "OAI.NumberTheory.Vojta.Unbounded.LinearForms.uniformFormsBound"
BELYI = "OAI.NumberTheory.Vojta.Unbounded.exists_belyi"
NEEDED = [TARGET, PREFIX + "PairwiseRationalDistances", "Ulam.plane_nonexistence",
          "Ulam.algebraic_obstruction", "Ulam.absolute_triples", FORMS, BELYI]
AXIOMS = ["propext", "Classical.choice", "Quot.sound"]


def now():
    return datetime.datetime.now(datetime.timezone.utc).isoformat()


def sha(path):
    with Path(path).open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def save(path, data):
    with path.open("x", encoding="utf-8") as f:
        json.dump(data, f, indent=2, sort_keys=True)
        f.write("\n")


def hashes(paths):
    return {str(p): sha(p) for p in paths}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def check(folder):
    def read(name):
        return json.loads((folder / name).read_text())
    plan, start, end = (read(name + ".json") for name in ("plan", "start", "end"))
    require(plan["id"] == start["id"] == end["id"] == folder.name, "id")
    require(sha(folder / "plan.json") == start["plan"], "plan mismatch")
    require(sha(folder / "start.json") == end["start"], "start mismatch")
    for name, digest in end["files"].items():
        require(sha(folder / name) == digest, name)
    print(folder.name, end["result"], end["exits"], flush=True)
    return plan, end


def record(folder, purpose, commands, inputs, paths, outputs, work):
    require(shutil.disk_usage(folder).free > 2 * 1024**3, "low disk space")
    inputs = hashes([Path(__file__).resolve(), *inputs])
    save(folder / "plan.json", dict(id=folder.name, purpose=purpose, cwd=str(folder),
         commands=commands, paths=paths, inputs=inputs, outputs=outputs,
         load=os.getloadavg(), free_bytes=shutil.disk_usage(folder).free))
    save(folder / "start.json", dict(id=folder.name, utc=now(), pid=os.getpid(),
         plan=sha(folder / "plan.json")))
    print("Started", folder.name, flush=True)
    os.environ.update(HOME=str(folder), XDG_CACHE_HOME=str(folder), TMPDIR=str(folder),
                      LEAN_NUM_THREADS="1", LEAN_PATH=os.pathsep.join(paths))
    result = "FAIL"
    codes = []
    try:
        work(codes)
        require(all((folder / f).is_file() for f in outputs), "output missing")
        require(inputs == hashes(inputs), "input changed during run")
        result = "PASS"
    except BaseException:
        (folder / "error.txt").write_text(traceback.format_exc())
        raise
    finally:
        files = {f.name: sha(f) for f in folder.iterdir()
                 if f.is_file() and f.name not in ("plan.json", "start.json")}
        save(folder / "end.json", dict(id=folder.name, utc=now(), exits=codes,
             start=sha(folder / "start.json"), result=result, files=files))
        check(folder)


def run(module, action, folder):
    require(module in ("Standalone", "Reference", "Official"), module)
    lean = Path(os.environ["LEAN"]).resolve()
    paths = [str(Path(p).resolve()) for p in os.environ["LEAN_PATH"].split(os.pathsep) if p]
    os.environ["LEAN_SYSROOT"] = str(lean.parent.parent)
    inputs = [lean]
    modules = [module]
    if module != "Reference":
        modules.append("Ulam")
    if module == "Official":
        modules.append("FormalConjectures.Wikipedia.ErdosUlamProblem")
    for name in modules:
        rel = name.replace(".", "/") + ".olean"
        obj = next(Path(p) / rel for p in paths if (Path(p) / rel).is_file())
        inputs.append(obj.resolve())
        src = SOURCES / (name + ".lean")
        built_src = obj.parent.parent / "src" / (name + ".lean")
        if built_src.is_file() and name != "FormalConjectures.Wikipedia.ErdosUlamProblem":
            src = built_src
        if src.is_file():
            inputs.append(src)
    folder.mkdir(parents=True)
    if action == "kernel":
        require(module != "Reference", "reference is a set of definitions")
        audit = (SOURCES / "Replay33.lean" if module == "Official"
                 else SCRIPTS / "DependencyReplay.lean")
        inputs.append(audit)
        command = [str(lean), "-j1", "--run", str(audit), module, TARGET, "with-forms", str(folder)]

        def work(codes):
            log = folder / "kernel.log"
            with log.open("xb") as f:
                codes.append(subprocess.run(command, cwd=folder, stdout=f,
                                            stderr=subprocess.STDOUT).returncode)
            text = log.read_text()
            print(text[-1400:], flush=True)
            require(codes == [0] and "kernel_success checked=" in text and
                    "uniformFormsBound_direct=true" in text and
                    "audit_success target=" + TARGET + " mode=with-forms" in text,
                    "kernel audit failed")
            rows = {l.split("\t")[2] for l in (folder / "declarations.tsv").read_text().splitlines()}
            require(set(NEEDED) <= rows, f"missing {set(NEEDED) - rows}")
            require(PREFIX + "erdos_ulam_problem" not in rows, "upstream placeholder")
            require("sorryAx" not in rows, "sorry dependency")

        record(folder, "Reconstruct proof closure in a fresh trust-zero Lean kernel",
               [command], inputs, paths, ["kernel.log", "declarations.tsv", "modules.tsv"], work)
    elif action == "export":
        exporter = Path(os.environ["EXPORTER"]).resolve()
        zstd = shutil.which("zstd")
        require(zstd, "missing zstd")
        inputs.extend([exporter, zstd])
        constants = REFS if module == "Reference" else [TARGET]
        commands = [[str(exporter), module, "--", *constants],
                    [zstd, "-q", "-T1", "-3", "-o", "terms.ndjson.zst"]]

        def work(codes):
            with (folder / "export.log").open("xb") as f:
                with subprocess.Popen(commands[0], cwd=folder, stdout=subprocess.PIPE, stderr=f) as proc:
                    compress = subprocess.Popen(commands[1], cwd=folder, stdin=proc.stdout, stderr=f)
                    proc.stdout.close()
                    codes.extend([proc.wait(), compress.wait()])
            require(codes == [0, 0] and not (folder / "export.log").read_text().strip(), "export")
            require((folder / "terms.ndjson.zst").stat().st_size > 100, "empty export")

        record(folder, "Export all declarations reachable from " + ", ".join(constants),
               commands, inputs, paths, ["export.log", "terms.ndjson.zst"], work)
    else:
        raise ValueError(action)


if __name__ == "__main__":
    os.umask(0o077)
    if sys.argv[1] == "inspect":
        for p in sys.argv[2:]:
            check(Path(p))
    else:
        run(sys.argv[2], sys.argv[1], Path(sys.argv[3]).resolve())
