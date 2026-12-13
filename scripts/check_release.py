"""Compare the checkout and optional downloads with the recorded proof checks."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / "lean"
EVIDENCE = ROOT / "docs/evidence"
TARGET = "Erdos364.erdos_364.variants.strong"


def sha(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def require(test, message):
    if not test:
        raise SystemExit("Mismatch in " + message)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--assets", type=Path, help="directory with all four v1.1.1 files")
    args = parser.parse_args()
    subprocess.run([sys.executable, "-IB", str(LEAN / "run.py"), "--verify-only"], check=True)
    spec = json.loads((ROOT / "scripts/spec.json").read_text())
    receipt = json.loads((EVIDENCE / "receipt.json").read_text())
    builds = json.loads((EVIDENCE / "builds.json").read_text())
    inventory = json.loads((LEAN / "contents.json").read_text())
    expected = set(inventory["core"] + inventory["additional"] + ["OneFile"])
    objects = builds["objects"]
    require(set(objects) == expected and len(objects) == 39, "application inventory")
    for module, row in objects.items():
        require(row["exit"] == 0 and row["source_sha256"] == sha(LEAN / (module + ".lean")), module)
    require(sha(LEAN / "SHA256SUMS") == spec["lean_manifest_sha256"] ==
            builds["source_manifest_sha256"], "Lean inventory")
    require(spec["olean_sha256"] == objects["OneFile"]["olean_sha256"] and
            spec["onefile_sha256"] == objects["OneFile"]["source_sha256"], "single-file build")
    require(receipt["proof_sha256"] == spec["archive_sha256"] ==
            builds["single_file_export_sha256"], "proof identity")
    require(sha(ROOT / "scripts/config.json") == spec["config_sha256"] ==
            receipt["config_sha256"], "checker configuration")
    require(sha(EVIDENCE / "checker.txt") == receipt["kernel_log_sha256"] and
            sha(EVIDENCE / "printed.txt") == receipt["printed_sha256"], "checker output")
    require(receipt["target"] == spec["theorem"] == TARGET, "target")
    require(receipt["verdict"] == "PASS" and receipt["checker_exit"] == receipt["unzip_exit"] == 0
            and receipt["checked"] == spec["checked"] == 104424, "recorded check")
    require(set(receipt["axioms"]) == {"Classical.choice", "Quot.sound", "propext"}, "axioms")
    controls = receipt["controls"]
    require(receipt["common_declarations"] == 17226 and
            controls["Erdos364.expected"] == receipt["type_sha256"] == spec["type_sha256"]
            and len(set(controls.values())) == len(controls) == 3, "statement comparison")

    sums = ROOT / "docs/SHA256SUMS"
    files = {name: digest for digest, name in
             (line.split("  ", 1) for line in sums.read_text().splitlines())}
    require(set(files) == {"erdos-364-strong.bib", "erdos-364-strong-proof.tar.gz",
                           "erdos-364-certificate.tar"}, "release inventory")
    require(files["erdos-364-strong-proof.tar.gz"] == spec["sources_sha256"], "source archive")
    archived = ROOT / "docs/releases/v1.1.1/erdos-364-strong.bib"
    require(files["erdos-364-strong.bib"] == sha(archived), "v1.1.1 citation")
    result = ROOT / "results/erdos-364-strong"
    for directory in (ROOT, result):
        citation = (directory / "CITATION.bib").read_text()
        require("```bibtex\n" + citation + "```" in (directory / "README.md").read_text(),
                f"embedded citation in {directory.name}")
    if args.assets:
        for name, digest in {**files, "SHA256SUMS": sha(sums)}.items():
            require(sha(args.assets / name) == digest, name)
        print("All four release files match the checkout.")
    print("Source and recorded evidence agree. This integrity check does not replay proofs.")


if __name__ == "__main__":
    main()
