"""Check the optional program theorem with the single-root proof and Nanoda.

Usage: python3 -IB tarski/program/replay.py PROOF NANODA NEW_OUTPUT
Requires Python 3.11 or later and zstd.
"""
from datetime import datetime, timezone
from hashlib import file_digest, sha256
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
from uuid import uuid4


def digest(file):
    with file.open("rb") as f:
        return file_digest(f, "sha256").hexdigest()


def save(label, **fields):
    with (out / (label + ".json")).open("x") as f:
        record = dict(id=uid, timestamp=datetime.now(timezone.utc).isoformat(), **fields)
        json.dump(record, f, indent=2)
        f.write("\n")


def require(test, msg):
    if not test:
        raise ValueError(msg)


here = Path(__file__).resolve().parent
proof, binary, out = [Path(v).resolve() for v in sys.argv[1:]]
manifest = here / "evidence/report.json"
report = json.loads(manifest.read_bytes())
cfg = here / "nanoda.json"
policy = json.loads(cfg.read_bytes())
require(policy["permitted_axioms"] == ["propext", "Classical.choice", "Quot.sound"] and
        policy["unpermitted_axiom_hard_error"] and not policy["unsafe_permit_all_axioms"] and
        policy["unknown_pp_declar_hard_error"], "checker policy")
suffix = here / "program-extension.ndjson.zst"
require(report["native_sha256"] == "88cec761e1e4c96f4685390318a261a48131ff28ced4ed1667fbb87e351181dc"
        and digest(suffix) == report["archive_sha256"], "proof manifest")
out.mkdir()
uid = str(uuid4())
command = [str(binary), str(cfg)]
inputs = {str(f):digest(f) for f in [Path(__file__).resolve(), proof, binary, cfg, manifest, suffix]}
target = out / "printed.txt"
streams = [["zstd", "-dcq", "--", str(x)] for x in (proof, suffix)]
save("intent", purpose="Check total program for FC codes including malformed inputs", cwd=str(out),
     command=command, streams=streams, output=str(target), inputs=inputs,
     free=shutil.disk_usage(out).free, load=os.getloadavg())
total = sha256()
parts = []
with target.open("xb") as f, subprocess.Popen(command, cwd=out, stdin=subprocess.PIPE,
     stdout=f, stderr=subprocess.STDOUT) as checker:
    save("start", pid=checker.pid)
    with checker.stdin as dst:
        for cmd in streams:
            h = sha256()
            with subprocess.Popen(cmd, stdout=subprocess.PIPE) as child, child.stdout as src:
                while data := src.read(1024 * 1024):
                    dst.write(data)
                    total.update(data)
                    h.update(data)
                require(child.wait() == 0, "decompression")
            parts.append(h.hexdigest())
    status = checker.wait()
text = target.read_text(errors="replace")
count = 244915 + report["extra_constants"]
matches = (status == 0 and parts == [report["native_sha256"], report["extension_sha256"]] and
           total.hexdigest() == report["result_sha256"] and
           text.endswith(f"Checked {count} declarations with no errors\n") and
           "theorem TarskiExponentialFunctionProblem.exists_total_program" in text and
           "theorem TarskiExponentialFunctionProblem.tarski_exponential_function_problem" in text)
save("end", pid=checker.pid, exit=status, streams=parts, proof=total.hexdigest(),
     printed=digest(target), matched=matches)
require(matches, "program proof or transcript mismatch")
print("Checked", count, "declarations with no errors")
print("Full stream SHA-256", total.hexdigest())
