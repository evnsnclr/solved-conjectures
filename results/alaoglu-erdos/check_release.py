"""Check the Alaoglu–Erdős checkout, recorded evidence and optional downloads."""
import argparse
import hashlib
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parent
TARGET = "ColossallyAbundantNumber.alaoglu_erdos_prime_powers_rational_conjecture"
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def sha(path):
    with path.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def load(path):
    return json.loads((ROOT / path).read_text())


def check(ok, detail):
    if not ok:
        raise SystemExit(f"Mismatch in {detail}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--assets", type=Path, help="directory with all four v1.2.0 files")
    assets = parser.parse_args().assets
    receipt = load("evidence/receipt.json")
    for name, digest in receipt["sha256"].items():
        check(sha(ROOT / name) == digest, name)
    selected = load("lean/selected.json")
    modules = selected["modules"]
    check(selected["revision"] == receipt["openai"] and len(modules) == 800, "upstream selection")
    for name, info in modules.items():
        data = (ROOT / "lean" / (name.replace(".", "/") + ".lean")).read_bytes()
        git_blob = b"blob %d\0" % len(data) + data
        check(hashlib.sha256(data).hexdigest() == info["sha256"] and
              hashlib.sha1(git_blob, usedforsecurity=False).hexdigest() == info["git"], name)
    app = receipt["application"]
    check(len(app) == 10 and {"CheckRoot.lean", "AlaogluErdos.lean", "CurrentProof.lean"} <= app.keys(),
          "application modules")
    for name, obj in app.items():
        check(sha(ROOT / "lean" / name) == obj["source_sha256"], name)
    check(all(job["status"] == 0 for job in receipt["jobs"].values()), "recorded jobs")
    kernel = receipt["kernel"]
    check(kernel["direct"] + kernel["support"] == kernel["checked"] == 134316 and
          kernel["trust_level"] == kernel["initial_declarations"] == kernel["generated_extras"] == 0,
          "Lean kernel")
    report = (ROOT / "evidence/kernel.txt").read_text()
    check("kernel_success checked=134316 generated_extras=0" in report and
          "audit_success target=" + TARGET + " " in report, "kernel output")
    axioms = load("evidence/axioms.json")
    check(receipt["target"] == TARGET and receipt["alternate"] == "OMA.rootWithCurrentH2" and
          {TARGET, receipt["alternate"], "OMA.fourForR1"} <= axioms.keys() and len(axioms) == 8 and
          all(set(items) == AXIOMS for items in axioms.values()), "theorems and axioms")

    expected = load("certificate/expected.json")
    comparison = load("evidence/comparison.json")
    check(comparison["verdict"] == "PASS" and comparison["mismatches"] == 0 and
          comparison["common"] == expected["common"] == 18082 and
          set(comparison["axioms"]) == AXIOMS, "comparison")
    controls = comparison["statement_fingerprints"]
    check(controls == expected["statement_fingerprints"] and
          len(set(controls.values())) == len(controls) == 4, "statement controls")
    for file in ("verify.py", "terms.py", "expected.json"):
        check(sha(ROOT / "certificate" / file) == comparison["inputs"][file], file)
    for mode, count in (("proof", 134319), ("reference", 18086)):
        row = receipt["nanoda"][mode]
        base = f"evidence/{mode}-"
        cfg = load(base + "config.json")
        check(set(cfg["permitted_axioms"]) == AXIOMS and cfg["unpermitted_axiom_hard_error"] and
              not cfg["unsafe_permit_all_axioms"] and
              sha(ROOT / (base + "config.json")) == row["inputs"]["config.json"], mode + " config")
        check(row["verdict"] == "PASS" and row["reader_code"] == row["checker_code"] == 0 and
              row["declarations"] == comparison[mode + "_count"] == expected[mode + "_count"] == count,
              mode + " replay")
        stream = mode + ".ndjson.zst"
        check(expected["streams"][stream] == row["inputs"][stream] == comparison["inputs"][stream],
              stream)
        for file in ("verify.py", "expected.json"):
            check(row["inputs"][file] == comparison["inputs"][file], mode + " " + file)
        check(sha(ROOT / (base + "printed.txt")) == row["printed"] and
              sha(ROOT / (base + "checker.txt")) == row["log"], mode + " checker output")

    dest = load("evidence/destination.json")
    check(sha(ROOT / "lean/Reference.lean") == sha(ROOT / "certificate/Reference.lean") ==
          dest["type_check"]["reference_sha256"] and dest["type_check"]["exit"] == 0 and
          sha(ROOT / "evidence/DestinationTypes.lean") == dest["type_check"]["source_sha256"],
          "destination type checks")
    tests = dest["tests"]
    check(all(tests[k]["verdict"] == "accepted" for k in ("original", "current", "r1")) and
          tests["h1"]["verdict"] == "rejected" and tests["h1"]["input_sha256"] ==
          sha(ROOT / "evidence/RejectedH1.lean.txt"), "local import test")

    citation = ROOT / "CITATION.bib"
    check("```bibtex\n" + citation.read_text() + "```" in (ROOT / "README.md").read_text(), "citation")
    sums = ROOT / "SHA256SUMS"
    files = {name: digest for digest, name in
             (line.split("  ", 1) for line in sums.read_text().splitlines())}
    check(set(files) == {"alaoglu-erdos-certificate.tar", "alaoglu-erdos-lean.tar.gz",
                         "alaoglu-erdos.bib"} and files["alaoglu-erdos.bib"] == sha(citation),
          "release contents")
    for name, record in receipt["release_archives"].items():
        check(files[name] == record["sha256"], name)
    if assets:
        for name, digest in {**files, "SHA256SUMS": sha(sums)}.items():
            check(sha(assets / name) == digest, name)
        print("All four v1.2.0 downloads match.")
    print("Alaoglu–Erdős sources and recorded evidence agree. This does not replay proofs.")


if __name__ == "__main__":
    main()
