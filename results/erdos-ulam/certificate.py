"""Nanoda, comparison against the separate reference and Lean's replay inventory."""
import csv
import hashlib
import json
import os
from pathlib import Path
import re
import runpy
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
replay = runpy.run_path(str(HERE / "replay.py"))
AXIOMS, TARGET, NEEDED, REFS, PREFIX, SCRIPTS, require, record, save = (
    replay[k] for k in ("AXIOMS", "TARGET", "NEEDED", "REFS", "PREFIX", "SCRIPTS",
                        "require", "record", "save"))


def nanoda(archive, kind, folder):
    require(kind in ("proof", "reference"), kind)
    printed = NEEDED if kind == "proof" else REFS + [PREFIX + "PairwiseRationalDistances"]
    binary = Path(os.environ["NANODA"]).resolve()
    zstd = shutil.which("zstd")
    template = SCRIPTS / "config.json"
    cfg = json.loads(template.read_text())
    cfg.update(pp_declars=printed)
    require(cfg["permitted_axioms"] == AXIOMS and not cfg["unsafe_permit_all_axioms"]
            and cfg["unpermitted_axiom_hard_error"] and cfg["unknown_pp_declar_hard_error"]
            and cfg["use_stdin"] and cfg["print_axioms"]
            and cfg["pp_output_path"] == "printed.txt", "checker policy")
    folder.mkdir(parents=True)
    save(folder / "config.json", cfg)
    commands = [[zstd, "-qdc", str(archive)], [str(binary), "config.json"]]

    def work(codes):
        (folder / "printed.txt").touch(exist_ok=False)
        with (folder / "checker.log").open("xb") as f:
            with subprocess.Popen(commands[0], cwd=folder, stdout=subprocess.PIPE, stderr=f) as source:
                proc = subprocess.Popen(commands[1], cwd=folder, stdin=source.stdout, stdout=f, stderr=f)
                source.stdout.close()
                codes.extend([source.wait(), proc.wait()])
        text = (folder / "checker.log").read_text()
        print(text[-700:], flush=True)
        match = re.fullmatch(r"Checked (\d+) declarations with no errors\s*", text)
        require(codes == [0, 0] and match, "checker")
        output = (folder / "printed.txt").read_text()
        require(all(k in output for k in [*printed, *AXIOMS]), "checker omitted declarations")
        save(folder / "accepted.json", dict(checked=int(match[1]), archive=replay["sha"](archive),
             kind=kind, checker=replay["sha"](binary), axioms=AXIOMS, printed=printed))

    record(folder, "Check " + kind + " proof terms with Nanoda", commands,
           [Path(__file__), archive, zstd, binary, template, folder / "config.json"], [],
           ["config.json", "checker.log", "printed.txt", "accepted.json"], work)


def fingerprint(data):
    raw = json.dumps(data, sort_keys=True, separators=(",", ":")).encode()
    return hashlib.sha256(raw).hexdigest()


def inventory(kernel, actual, pinned):
    """Compare every declaration name and kind. Separately check origins in Lean."""
    kinds = dict(inductive="types", constructor="ctors", recursor="recs", theorem="thm",
                 definition="def", opaque="opaque", quotient="quot", axiom="axiom")
    names, modules, direct = {}, {}, set()
    with (kernel / "declarations.tsv").open() as f:
        for row in csv.DictReader(f, delimiter="\t", quoting=csv.QUOTE_NONE):
            name = row["name"]
            require(name not in names and row["unsafe"] == row["partial"] == "false", name)
            names[name] = kinds[row["kind"]]
            modules[name] = row["module"]
            require(row["phase"] in ("direct", "support"), name)
            if row["phase"] == "direct":
                direct.add(name)
    require(names == {name: item[0] for name, item in actual.items()}, "name or kind mismatch")
    require(set(NEEDED) <= direct and set(REFS).isdisjoint(names), "reachability")
    require(modules[TARGET] == ("Official" if pinned else "Standalone"), "root module")
    fc = {n: m for n, m in modules.items() if m.startswith("FormalConjectures")}
    predicate = PREFIX + "PairwiseRationalDistances"
    require(fc == ({predicate: "FormalConjectures.Wikipedia.ErdosUlamProblem"} if pinned else {}),
            "unexpected Formal Conjectures dependencies")
    require(pinned or modules[predicate] == "Standalone", "predicate origin")
    origins = set(modules.values())
    require(origins == {s.split("\t")[0] for s in (kernel / "modules.tsv").read_text().splitlines()},
            "module list mismatch")
    return dict(names_and_kinds_sha256=fingerprint(names), modules=len(origins),
                oai_modules=sum(m.startswith("OAI.") for m in origins),
                oai_declarations=sum(m.startswith("OAI.") for m in modules.values()),
                direct=len(direct), support=len(names) - len(direct), formal_conjectures=fc,
                proof_table_sha256=fingerprint(actual))


def compare(proof, reference, kernel, folder, pinned=False):
    require(__debug__, "Python assertions required")
    _, end = replay["check"](kernel)
    require(end["result"] == "PASS" and end["exits"] == [0], "kernel receipt")
    folder.mkdir(parents=True)
    original = terms = SCRIPTS / "terms.py"
    if pinned:
        # Use the existing 3.1 fingerprint algorithm with the project's version guard.
        source = original.read_bytes()
        require(source.count(b"4.34.1") == 1, "unexpected guard")
        terms = folder / "terms33.py"
        terms.write_bytes(source.replace(b"4.34.1", b"4.33.1"))
    compute = runpy.run_path(str(terms))["compute"]
    command = [sys.executable, "-IB", str(Path(__file__).resolve()),
               "compare-pinned" if pinned else "compare",
               str(proof), str(reference), str(kernel), str(folder)]

    def work(codes):
        expected = compute(reference)
        actual = compute(proof)
        details = inventory(kernel, actual, pinned)
        details["reference_table_sha256"] = fingerprint(expected)
        for ds in [expected, actual]:
            require({k for k, row in ds.items() if row[0] == "axiom"} == set(AXIOMS), "axioms")
        require(all(actual[n][0] == "thm" and actual[n][2] for n in NEEDED
                    if n != PREFIX + "PairwiseRationalDistances"), "proof missing")
        require(PREFIX + "erdos_ulam_problem" not in actual, "upstream proof imported")
        require(all(expected[n][0] == "def" and expected[n][2] for n in REFS), "references")
        controls = {n: expected[n][2] for n in REFS}
        require(len(set(controls.values())) == 4, "negative controls indistinct")
        require(actual[TARGET][1] == controls[REFS[0]], "theorem type differs from the reference")
        require(actual["Ulam.plane_nonexistence"][1] == controls[PREFIX + "expanded"],
                "expanded plane predicate differs from the reference")
        shared = set(expected) & set(actual)
        require({PREFIX + "PairwiseRationalDistances", "Dense", "EuclideanSpace",
                 "Dist.dist", "Real", "Rat", "Fin", "Set", "Exists", "And", "Not"} <= shared,
                "missing shared definitions")
        different = sorted(k for k in shared if expected[k] != actual[k])
        require(not different, "shared declarations differ " + str(different[:10]))
        save(folder / "comparison.json", dict(target=TARGET, theorem_type=actual[TARGET][1],
             inventory=details,
             controls=controls, axioms=sorted(AXIOMS), declarations=len(actual),
             reference_declarations=len(expected), shared=len(shared), nonmatching=different,
             proof_archive=replay["sha"](proof), reference_archive=replay["sha"](reference),
             predicate=actual[PREFIX + "PairwiseRationalDistances"],
             proof_sha256=actual[TARGET][2], required={k: actual[k] for k in NEEDED},
             shared_name_list_sha256=replay["hashlib"].sha256("\n".join(sorted(shared)).encode()).hexdigest()))
        codes.append(0)
        print("Matched", len(shared), "shared declarations and theorem type. Controls differ.")
        print("Matched all", len(actual), "declaration names and kinds with the Lean replay.")

    record(folder, "Compare canonical exported statements and common dependencies", [command],
           [Path(__file__), proof, reference, original, terms, sys.executable, shutil.which("zstd"),
            kernel / "declarations.tsv", kernel / "modules.tsv", kernel / "end.json"],
           [], ["comparison.json"], work)


if __name__ == "__main__":
    os.umask(0o077)
    if sys.argv[1] in ("compare", "compare-pinned"):
        compare(*(Path(p).resolve() for p in sys.argv[2:]), pinned=sys.argv[1] == "compare-pinned")
    else:
        nanoda(Path(sys.argv[2]).resolve(), sys.argv[1], Path(sys.argv[3]).resolve())
