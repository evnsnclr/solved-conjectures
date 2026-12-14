"""Export only OMA.S_oeis_a110464.main from a completed application build
and replay its proof in Nanoda. Use Python 3.11+, Lean 4.34.1 and zstd.

Adapted from results/ramanujan-oeis-a000705/certificate/{regenerate,verify}.py
at 829a76b2ed73547e0b6a92ddf9e15b241ad7a32f. The supplied exporter and checker
are trusted executables. Their SHA-256 hashes are recorded for each run.
The separate Lean comparison checks correspondence to the independent reference.
"""
import argparse
import datetime
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess as sp
import sys
import uuid


SCRIPT = Path(__file__).resolve()
ROOT = SCRIPT.parents[2]
TARGET = "OMA.S_oeis_a110464.main"
PREDICATE = "OMA.S_oeis_a110464.OddlyCA"
AXIOMS = ["propext", "Classical.choice", "Quot.sound"]
THEOREMS = [
    TARGET, "OddCA.shared", "OddCA.include_one", "OddCA.maxExp_of_odd",
    "OddCA.ratio", "OddCA.no_two_ties", "CARatiosFC.isMaxExp_iff",
    "CARatiosFC.tie_rpow_rat", "CARatiosFC.tie_lt_one",
    "ColossallyAbundantNumber.alaoglu_erdos_prime_powers_rational_conjecture",
    "OAI.NumberTheory.Transcendence.Exponential.four_exponentials_conjecture",
]


def now():
    return datetime.datetime.now(datetime.timezone.utc).isoformat()


def sha(path):
    with path.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def save(path, data):
    with path.open("x") as f:
        json.dump(data, f, indent=2, sort_keys=True)
        f.write("\n")


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def verify_bindings(build, record):
    app = build / "application"
    search = record["search"].split(os.pathsep)
    require(all(Path(p).is_absolute() for p in search), "Nonabsolute Lean search path")
    require(Path(search[0]).resolve() == app, "The application must come first")
    require(record["target"] == TARGET, "Unexpected target")
    for base, key, entry in [
        (app, "objects", "OddCA.olean"),
        (ROOT, "sources", "results/oeis-a110464/lean/OddCA.lean"),
    ]:
        bindings = record[key]
        require(entry in bindings, f"Missing {entry} in {key}")
        for name, digest in bindings.items():
            path = base / name
            require(not Path(name).is_absolute() and path.resolve().is_relative_to(base),
                    f"Invalid {key} path {name}")
            require(sha(path) == digest, f"Build digest mismatch for {name}")
    for path in app.rglob("*.olean"):
        require(str(path.relative_to(app)) in record["objects"], f"Unbound object {path}")


def pipeline(out, run, env, label, commands, inputs, result):
    """Record the two commands before launch and retain both exit statuses."""
    log = out / (label + ".log")
    rec = dict(run=run, stage=label, start=now(), cwd=str(out), commands=commands,
               inputs=inputs, result=str(result), log=str(log), plan=sha(out / "plan.json"))
    save(out / (label + ".start.json"), rec)
    print(rec["start"], run, label, flush=True)
    jobs = []
    try:
        with log.open("xb") as messages:
            reader = sp.Popen(commands[0], cwd=out, env=env, stderr=messages, stdout=sp.PIPE)
            jobs.append(reader)
            try:
                writer = sp.Popen(commands[1], cwd=out, env=env, stderr=messages,
                                  stdin=reader.stdout, stdout=messages)
                jobs.append(writer)
            finally:
                reader.stdout.close()
            rec.update(launched=now(), pids=[p.pid for p in jobs])
            save(out / (label + ".launch.json"), rec)
            writer.wait()
            reader.wait()
    finally:
        for p in jobs:
            if p.poll() is None:
                p.terminate()
        rec.update(end=now(), pids=[p.pid for p in jobs], codes=[p.wait() for p in jobs],
                   result_sha256=sha(result) if result.is_file() else None,
                   log_sha256=sha(log) if log.is_file() else None)
        save(out / (label + ".end.json"), rec)
    require(rec["codes"] == [0, 0], f"{label} failed, inspect {log}")
    require(result.stat().st_size > 0, f"Empty {result}")
    return rec


def replay(args, run, out):
    build = args.build.resolve()
    require(not out.is_relative_to(build / "application"), "Choose a separate output path")
    manifest = build / "build.json"
    payload = manifest.read_bytes()
    record = json.loads(payload)
    verify_bindings(build, record)
    temp = out / "tmp"
    temp.mkdir()
    env = dict(os.environ, LEAN_NUM_THREADS="2", LEAN_PATH=record["search"], TMPDIR=str(temp))
    lean, zstd = shutil.which("lean"), shutil.which("zstd")
    require(lean and zstd, "Put Lean 4.34.1 and zstd on PATH")
    version = sp.check_output([lean, "--version"], text=True, cwd=out, env=env).strip()
    require("version 4.34.1" in version and "5045d0056413266e57c625dcd7c365b10e377c52" in version,
            f"Wrong Lean release {version}")
    prefix = sp.check_output([lean, "--print-prefix"], text=True, cwd=out, env=env).strip()
    env["LEAN_SYSROOT"] = prefix
    exporter, checker = args.exporter.resolve(), args.checker.resolve()
    config, proof, printed = out / "config.json", out / "proof.ndjson.zst", out / "printed.txt"
    save(config, dict(use_stdin=True, permitted_axioms=AXIOMS, unpermitted_axiom_hard_error=True,
                      unsafe_permit_all_axioms=False, num_threads=2, stack_size_bytes=268435456,
                      nat_extension=True, string_extension=True, pp_declars=[PREDICATE, *THEOREMS],
                      pp_output_path=printed.name, unknown_pp_declar_hard_error=True,
                      print_axioms=True, print_success_message=True,
                      pp_options=dict(proofs=False, notation=False, width=120)))
    files = [SCRIPT, config, exporter, checker, Path(zstd), Path(prefix) / "bin/lean"]
    inputs = {str(p): sha(p) for p in files}
    inputs[str(manifest)] = hashlib.sha256(payload).hexdigest()

    def recheck():
        for path, digest in inputs.items():
            require(sha(Path(path)) == digest, f"Changed input {path}")
        verify_bindings(build, record)

    export = [[str(exporter), "OddCA", "--", TARGET],
              [zstd, "-T1", "-3", "-q", "-o", str(proof)]]
    check = [[zstd, "-qdc", str(proof)], [str(checker), config.name]]
    save(out / "plan.json", dict(run=run, purpose="Export and replay the A110464 root",
                                 start=now(), target=TARGET, cwd=str(out), inputs=inputs,
                                 toolchain=version, search=record["search"], sysroot=prefix,
                                 threads=2, tmp=str(temp), export=export, check=check,
                                 outputs=[str(proof), str(printed), str(out / "pass.json")]))
    recheck()
    first = pipeline(out, run, env, "export", export, inputs, proof)
    recheck()
    digest = first["result_sha256"]
    printed.touch(exist_ok=False)
    second = pipeline(out, run, env, "checker", check, {**inputs, str(proof): digest}, printed)
    recheck()
    require(sha(proof) == digest, "Proof stream changed during replay")
    message = (out / "checker.log").read_text()
    match = re.fullmatch(r"Checked ([1-9][0-9]*) declarations with no errors\s*", message)
    require(match, f"Unexpected Nanoda result {message[-1000:]}")
    text = printed.read_text()
    for kind, names in [("theorem", THEOREMS), ("def", [PREDICATE]), ("axiom", AXIOMS)]:
        # Nanoda appends .{u} to declarations with universe parameters.
        actual = re.findall(r"^" + kind + r" (\S+)", text, re.M)
        require(sorted(n.split(".{")[0] for n in actual) == sorted(names),
                f"Unexpected {kind} declarations in {printed}: {actual}")
    return dict(target=TARGET, declarations=int(match[1]), axioms=AXIOMS, packed=digest,
                printed=second["result_sha256"], log=second["log_sha256"],
                build=inputs[str(manifest)], exporter=inputs[str(exporter)],
                checker=inputs[str(checker)], plan=sha(out / "plan.json"))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", required=True, type=Path, help="Directory with build.json and application/")
    parser.add_argument("--out", required=True, type=Path, help="New output directory")
    parser.add_argument("--exporter", required=True, type=Path, help="Trusted lean4export binary")
    parser.add_argument("--checker", required=True, type=Path, help="Trusted nanoda_bin binary")
    args = parser.parse_args()
    os.umask(0o077)
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=False)
    run = uuid.uuid4().hex
    rec = dict(run=run, start=now(), cwd=str(Path.cwd()), cmd=sys.orig_argv,
               pid=os.getpid(), out=str(out), target=TARGET)
    save(out / "start.json", rec)
    try:
        summary = replay(args, run, out)
    except BaseException as error:
        save(out / "end.json", dict(**rec, end=now(), status="failed", error=repr(error)))
        raise
    save(out / "end.json", dict(**rec, end=now(), status="complete"))
    save(out / "pass.json", dict(run=run, verdict="PASS", end=now(), **summary))
    print("PASS Nanoda", TARGET, summary["declarations"], flush=True)


if __name__ == "__main__":
    main()
