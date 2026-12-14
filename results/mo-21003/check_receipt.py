"""Check the tracked MO 21003 evidence for internal consistency without running either kernel."""
import csv
import hashlib
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
OUT = HERE / "evidence"
AXIOMS = ["propext", "Classical.choice", "Quot.sound"]


def check(condition, message):
    if not condition:
        raise ValueError(message)


def verify(folder, version):
    record = json.loads((folder / "receipt.json").read_text())
    for name, digest in record["sha256"].items():
        with (ROOT / name).open("rb") as stream:
            check(hashlib.file_digest(stream, "sha256").hexdigest() == digest, name)
    for src in [HERE, HERE / "curve"]:
        for path in src.glob("*.lean"):
            check(str(path.relative_to(ROOT)) in record["sha256"], path)

    runs = record["receipts"]
    for name, run in runs.items():
        if "exits" in run:
            check(run["exits"] and not any(run["exits"]), name)
        else:
            check(name == "build" and run["successful"] == 1372, name)
    with (folder / "modules.tsv").open() as stream:
        rows = list(csv.DictReader(stream, delimiter="\t"))
    modules = {r["module"]: r for r in rows}
    check(len(rows) == len(modules) == runs["build"]["successful"], "build")
    check(version in record["build"]["version"], "toolchain")
    check(runs["build"]["inherited"] == 0, "clean build")
    check({r["producer"] for r in rows} == {runs["build"]["id"]}, "producer")
    ml = json.loads((folder / "mathlib.json").read_text())
    check(ml["modules"] == sum(ml["module_groups"].values()) == 8908, "Mathlib source count")
    check(ml["packages"]["exit"] == ml["mathlib"]["exit"] == 0, "dependency build")
    check(ml["Mathlib_olean"] == record["build"]["external"]["Mathlib"], "Mathlib object")
    check(hashlib.sha256((folder / "packages.txt").read_bytes()).hexdigest() == ml["packages"]["log"],
          "package list")
    reached = {m for m, row in modules.items() if row["reached"] == "1"}
    check({"ExactRoot", "NoPairing"} <= reached, "reachability")
    check("OMAStatements.S_mo_21003" not in reached and "Reference" not in reached, "independence")
    expected = dict(json.loads((HERE / "openai.json").read_text())["sha256"])
    expected.update(json.loads((HERE / "curve/rr.json").read_text())["compiled_source"])
    expected.update({k: v for k, v in record["dependencies"].items() if k.startswith("OAI.")})
    expected["OMAStatements.S_mo_21003"] = record["dependencies"]["target"]
    expected.update({Path(name).stem: digest for name, digest in record["sha256"].items()
                     if name.startswith("results/mo-21003/") and name.endswith(".lean")})
    actual = {m: r["source_sha256"] for m, r in modules.items()}
    check(actual == expected, "module source digests")
    audit = record["root"]
    inventory, proof, reference = (audit[k] for k in ("inventory", "nanoda", "reference"))
    check(inventory["root"] == "OMA.disproof", "root")
    check(inventory["axioms"] == proof["axioms"] == reference["axioms"] == AXIOMS, "axioms")
    check({"OMA.S_mo_21003.main", "sorryAx"} <= set(inventory["excluded"]), "admissions")
    check({"OMA.disproof", "MO21003.no_pairing", "MO21003.adjoint_existence",
           "OAI.NumberTheory.Vojta.geometric_and_arithmetic_setup",
           "OAI.NumberTheory.Vojta.strong_bombieri_lang"} <= set(inventory["required"]), "inputs")
    check(proof["checker"] == reference["checker"] == record["dependencies"]["nanoda_bin"], "checker")
    comparison = json.loads((folder / "comparison.json").read_text())
    n = inventory["direct"] + inventory["support"]
    check(n == inventory["declarations"] == proof["checked"] == comparison["declaration_count"], "counts")
    kernel_log = (folder / "kernel.txt").read_text()
    for marker in (f"kernel_start empty=0 trust=0 declarations={n}",
                   f"kernel_success checked={n} generated_extras=0", "audit_success target=OMA.disproof "):
        check(marker in kernel_log, marker)
    for kind, result, export, log in (("proof", proof, "export", "checker.txt"),
                                     ("reference", reference, "reference", "reference-checker.txt")):
        check(result["archive"] == runs[export]["files"]["terms.ndjson.zst"] == comparison[kind], kind)
        check(f"Checked {result['checked']} declarations with no errors" in (folder / log).read_text(), log)
    controls = comparison["independent_definitions"]
    check(comparison["hypothesis_count_removed"] == comparison["different"] == 0, "comparison")
    check(comparison["shared"] + len(controls) == reference["checked"], "reference coverage")
    check(len(set(controls.values())) == 3, "controls")
    check(comparison["type"] == comparison["exact_conclusion"] == controls["Reference21003.expected"], "type")
    print(f"Consistent recorded evidence for Lean {version} OMA.disproof ({n:,} declarations). No kernel run.")


if __name__ == "__main__":
    for row in (HERE / "SHA256SUMS").read_text().splitlines():
        digest, name = row.split("  ", 1)
        check(hashlib.sha256((HERE / name).read_bytes()).hexdigest() == digest, name)
    verify(OUT, "4.34.1")
