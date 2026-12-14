"""Check the A000705 sources, recorded results and optional v1.4.0 downloads."""
import argparse
import hashlib
import json
from pathlib import Path
import tarfile

ROOT = Path(__file__).resolve().parent
TARGET = "OMA.S_oeis_a000705.main"
STEM = "ramanujan-oeis-a000705"
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def check(ok, detail):
    if not ok:
        raise SystemExit(f"Mismatch in {detail}")


def sha(path):
    with path.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def load(name):
    return json.loads((ROOT / name).read_bytes())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--assets", type=Path, help="directory with all six v1.4.0 files")
    assets = parser.parse_args().assets
    r = load("evidence/receipt.json")
    for name, h in r["sha256"].items():
        check(sha(ROOT / name) == h, name)
    selected = load("lean/selected.json")
    modules = selected["modules"]
    check(selected["revision"] == r["openai"] and len(modules) == 800, "OpenAI selection")
    for name, entry in modules.items():
        data = (ROOT / "lean" / (name.replace(".", "/") + ".lean")).read_bytes()
        blob = b"blob %d\0" % len(data) + data
        check(hashlib.sha256(data).hexdigest() == entry["sha256"] and
              hashlib.sha1(blob, usedforsecurity=False).hexdigest() == entry["git"], name)

    check(r["target"] == TARGET and len(r["application"]) == 25, "application")
    for name, row in r["application"].items():
        p = ROOT / "lean" / (name + ".lean")
        check(sha(p if p.exists() else p.parent / "checks" / p.name) == row["source"], name)
    axioms = load("evidence/axioms.json")
    check(len(axioms) == 27 and {TARGET, "OMA.oeisH2"} <= set(axioms) and
          all({a.strip() for a in items} == AXIOMS for items in axioms.values()), "axioms")
    for name, count, mode in [("root", 134457, "final"), ("kernel", 134662, "suite")]:
        log = (ROOT / "evidence" / (name + ".txt")).read_text()
        for line in (f"kernel_start empty=0 trust=0 declarations={count}",
                     f"kernel_success checked={count} generated_extras=0",
                     f"audit_success target={TARGET} mode={mode}",
                     "literal_application_of_R1_to_H1_and_H2=true"):
            check(line in log, line)

    c = load("evidence/comparison.json")
    check(c["verdict"] == "PASS" and c["common"] == 18711 and c["mismatches"] == 0 and
          c["theorem_types"]["OMA.S_oeis_a000705.expected"] == TARGET and
          len(c["theorem_types"]) == 21 and len(c["compared_definitions"]) == 11 and
          set(c["axioms"]) == AXIOMS, "correspondence")
    fp = c["statement_fingerprints"]
    check(len(c["controls"]) == 9 and all(fp[a] != fp[b] for a, b in c["controls"].items()),
          "changed specifications")
    for name in ("claims.py", "verify.py", "terms.py"):
        check(sha(ROOT / "certificate" / name) == c["inputs"][name], name)
    for mode, count in [("proof", 134662), ("reference", 18743)]:
        row = r["nanoda"][mode]
        prefix = "evidence/" + mode + "-"
        config = load(prefix + "config.json")
        check(set(config["permitted_axioms"]) == AXIOMS and config["unpermitted_axiom_hard_error"]
              and not config["unsafe_permit_all_axioms"], mode + " axiom policy")
        check(row["verdict"] == "PASS" and row["checker_code"] == row["reader_code"] == 0 and
              row["declarations"] == c[mode + "_count"] == count, mode)
        check(row["log"] == sha(ROOT / (prefix + "checker.txt")) and
              row["printed"] == sha(ROOT / (prefix + "printed.txt")) and
              row["inputs"]["config.json"] == sha(ROOT / (prefix + "config.json")), mode + " logs")
        stream = mode + ".ndjson.zst"
        check(row["inputs"][stream] == r["independent_replay"][mode] == c["inputs"][stream], stream)
    check(r["export"]["packed"] == c["inputs"]["proof.ndjson.zst"] and
          r["export"]["raw"] == r["export"]["original_raw"], "regenerated proof")
    citation = ROOT / "CITATION.bib"
    check("```bibtex\n" + citation.read_text() + "```" in (ROOT / "README.md").read_text(), "citation")
    sums = ROOT / "SHA256SUMS"
    files = {name: h for h, name in (line.split("  ", 1) for line in sums.read_text().splitlines())}
    check(set(files) == {STEM + suffix for suffix in (".bib", "-lean.tar.gz", "-elementary.tar.gz",
          "-certificate.tar")} | {"prime-ratios.pdf"}, "release inventory")
    check(files[STEM + ".bib"] == sha(citation) and
          files["prime-ratios.pdf"] == sha(ROOT / "proof/prime-ratios.pdf") and
          files[STEM + "-certificate.tar"] == r["archive_replay"]["archive"], "published digests")
    if assets:
        for name, h in {**files, "SHA256SUMS": sha(sums)}.items():
            check(sha(assets / name) == h, name)
        with tarfile.open(assets / (STEM + "-lean.tar.gz")) as archive:
            for member in archive:
                if member.isfile() and member.name.endswith((".lean", ".py")):
                    name = member.name.split("/", 1)[1]
                    check(archive.extractfile(member).read() == (ROOT / "lean" / name).read_bytes(), name)
        with tarfile.open(assets / (STEM + "-certificate.tar")) as archive:
            for member in archive:
                name = member.name.split("/", 1)[-1]
                if name.endswith((".lean", ".py")):
                    check(archive.extractfile(member).read() == (ROOT / "certificate" / name).read_bytes(), name)
                if name.endswith(".ndjson.zst"):
                    check(hashlib.file_digest(archive.extractfile(member), "sha256").hexdigest()
                          == c["inputs"][name], name)
        print("All six downloads and their proof inputs match.")
    print("Source and recorded evidence agree. This check does not replay proofs.")


if __name__ == "__main__":
    main()
