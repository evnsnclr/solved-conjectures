"""Check the published record or reconcile fresh verifier outputs. No proof replay here."""
import argparse
import hashlib
import json
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
EVIDENCE = HERE / "evidence"
build = runpy.run_path(str(HERE / "build.py"))
cert = runpy.run_path(str(HERE / "certificate.py"))
replay = cert["replay"]
sha, read, require = build["sha"], build["read"], build["require"]
AXIOMS, PREFIX, TARGET = (replay[k] for k in ("AXIOMS", "PREFIX", "TARGET"))
DIGEST = "4fdb4f835417cbf1cf346a74c892f5e4ac98af5bb3435821725d47f22256783f"
BLOB = "ce20a409aad9a8e9f24f2088825b67c0d78e793b"
VERSIONS = {"4.33.1": ("Official", 105028, 16727), "4.34.1": ("Standalone", 105373, 16771)}
STAGES = {"kernel": 1, "proof": 2, "reference": 2, "checked-proof": 2,
          "checked-reference": 2, "compare": 1}


def target(file):
    b = file.read_bytes()
    blob = hashlib.sha1(b"blob " + str(len(b)).encode() + b"\0" + b).hexdigest()
    require(sha(file) == DIGEST and blob == BLOB, "wrong Formal Conjectures file")
    lines = b.decode().splitlines()
    definition = "\n".join(lines[43:45])
    require(lines[55] == "theorem erdos_ulam_problem :" and lines[56].endswith(" := by"), "header")
    positive = lines[56].strip().removesuffix(" := by")
    for module in ("Standalone", "Reference"):
        src = (HERE / "lean" / (module + ".lean")).read_text()
        require(src.count(definition) == 1 and src.count("¬ (" + positive + ")") == 1, module)
    official = (HERE / "lean/Official.lean").read_text()
    require("theorem OMA.disproof : ¬ (type_of% @ErdosUlamProblem.erdos_ulam_problem) :=" in official,
            "direct import signature")
    print("Matched the original file, predicate and polarity.")


def source_map(pinned):
    return {m: build["digest"](s.encode()) for m, s in build["sources"](pinned).items()}


def compare_result(c, version):
    mod, total, shared = VERSIONS[version]
    inv, controls = c["inventory"], c["controls"]
    require(c["target"] == TARGET and c["axioms"] == sorted(AXIOMS), "root or axioms")
    require(c["declarations"] == total == inv["direct"] + inv["support"], "closure size")
    require(c["shared"] == shared == c["reference_declarations"] - 4 and not c["nonmatching"],
            "reference disagreement")
    require(set(controls) == set(replay["REFS"]) and len(set(controls.values())) == 4, "controls")
    require(c["theorem_type"] == controls[PREFIX + "expected"] == c["required"][TARGET][1],
            "named conclusion")
    require(c["required"]["Ulam.plane_nonexistence"][1] == controls[PREFIX + "expanded"],
            "expanded conclusion")
    predicate = PREFIX + "PairwiseRationalDistances"
    require(c["predicate"] == c["required"][predicate] and c["predicate"][0] == "def"
            and c["predicate"][2], "distance predicate")
    require(inv["formal_conjectures"] == ({predicate: build["FC"]} if mod == "Official" else {})
            and inv["oai_modules"] == 567, "origins")
    require(set(c["required"]) == set(replay["NEEDED"]), "required declarations")
    for n, row in c["required"].items():
        if n != predicate:
            require(row[0] == "thm" and row[2], n)


def check_kernel(log, version, c):
    mod, total, _ = VERSIONS[version]
    inv = c["inventory"]
    for line in (f"target={TARGET} origin={mod} kind=theorem ",
                 f"closure_size={total} direct={inv['direct']} additional_support={inv['support']} "
                 f"modules={inv['modules']} oai_decls={inv['oai_declarations']}",
                 "axioms=#[propext, Classical.choice, Quot.sound] undeclared_foundation=#[] unsafe=#[] partial=#[]",
                 "opaque_with_partial_or_unsafe_sibling=#[]", "comparators=#[] unknown_origins=#[]",
                 "uniformFormsBound_direct=true in_full_closure=true",
                 f"kernel_start empty=0 trust=0 declarations={total}",
                 f"kernel_success checked={total} generated_extras=0 ",
                 f"audit_success target={TARGET} mode=with-forms "):
        require("\n" + line in log, line)


def read_runs(dirs, version):
    """Require all six run chains, both checked archives, and the same inputs at comparison."""
    stages, inputs = {}, {}
    for stage, n in STAGES.items():
        path = dirs[stage].resolve()
        plan, end = replay["check"](path)
        require(end["exits"] == [0] * n and end["result"] == "PASS", stage)
        require(set(plan["outputs"]) <= end["files"].keys(), "incomplete " + stage)
        inputs[stage] = plan["inputs"]
        stages[stage] = dict(id=path.name, started=read(path / "start.json")["utc"],
                             completed=end["utc"], result=end["result"], exits=end["exits"],
                             receipt_sha256=sha(path / "end.json"))
    c = read(dirs["compare"] / "comparison.json")
    compare_result(c, version)
    kernel = dirs["kernel"]
    check_kernel((kernel / "kernel.log").read_text(), version, c)
    for name in ("modules.tsv", "declarations.tsv", "end.json"):
        require(sha(kernel / name) in inputs["compare"].values(), "kernel input " + name)
    for kind in ("proof", "reference"):
        checked = dirs["checked-" + kind]
        a = read(checked / "accepted.json")
        arc = sha(dirs[kind] / "terms.ndjson.zst")
        require(arc == a["archive"] == c[kind + "_archive"] and arc in inputs["compare"].values()
                and arc in inputs["checked-" + kind].values(), kind + " archive")
        count = c["declarations" if kind == "proof" else "reference_declarations"]
        require(a["checked"] == count and a["kind"] == kind and a["axioms"] == AXIOMS
                and a["checker"] in inputs["checked-" + kind].values(), kind + " receipt")
        require((checked / "checker.log").read_text().strip() ==
                f"Checked {count} declarations with no errors", kind + " checker log")
        cfg = read(ROOT / "scripts/config.json")
        cfg["pp_declars"] = replay["NEEDED"] if kind == "proof" else (
            replay["REFS"] + [PREFIX + "PairwiseRationalDistances"])
        require(read(checked / "config.json") == cfg and a["printed"] == cfg["pp_declars"], "config")
    return c, stages


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--target", type=Path, help="original ErdosUlamProblem.lean")
    parser.add_argument("--runs", type=Path, help="directory of fresh runs from VERIFY.md")
    args = parser.parse_args()
    if args.target:
        target(args.target)
    receipt = read(EVIDENCE / "receipt.json")
    require(receipt["target"]["sha256"] == DIGEST and receipt["target"]["git_blob"] == BLOB,
            "target pins")
    require(receipt["openai_math"] == build["PIN"], "arithmetic pin")
    for name, digest in receipt["shared_files"].items():
        require(sha(ROOT / name) == digest, name)
    for line in (HERE / "SHA256SUMS").read_text().splitlines():
        digest, name = line.split("  ", 1)
        require(sha(HERE / name) == digest, name)
    citation = (HERE / "CITATION.bib").read_text()
    require("\x60\x60\x60bibtex\n" + citation + "\x60\x60\x60" in (HERE / "README.md").read_text(),
            "BibTeX")
    saved = {}
    for v, (mod, total, _) in VERSIONS.items():
        r = receipt["builds"][v]
        src = source_map(mod == "Official")
        require(len(src) == 662 and cert["fingerprint"](src) == r["sources_sha256"]
                and src["Ulam"] == r["ulam_sha256"] and src[mod] == r["entry_sha256"], "sources")
        d = EVIDENCE / v
        for name, digest in r["evidence"].items():
            require(sha(d / name) == digest, name)
        for stage, n in STAGES.items():
            run = r["runs"][stage]
            require(run["result"] == "PASS" and run["exits"] == [0] * n, stage)
        c = saved[v] = read(d / "comparison.json")
        compare_result(c, v)
        check_kernel((d / "lean.txt").read_text(), v, c)
        require("'OMA.disproof' depends on axioms: [propext, Classical.choice, Quot.sound]" in
                (d / "axioms.txt").read_text(), "axiom report")
        for name, kind in (("nanoda.txt", "proof"), ("reference.txt", "reference")):
            n = total if kind == "proof" else c["reference_declarations"]
            output = (d / name).read_text()
            require(output.startswith(f"Checked {n} declarations with no errors\n")
                    and all("axiom " + a in output for a in AXIOMS), name)
            require(c[kind + "_archive"] == r[kind + "_sha256"], kind + " archive")
        print(v, mod, total, "recorded declarations and source inventory agree.")
    for key in ("theorem_type", "controls", "predicate"):
        require(saved["4.33.1"][key] == saved["4.34.1"][key], "cross-version " + key)
    if args.runs:
        d = args.runs.resolve()
        plan, end = build["inspect"]((d / "build").resolve())
        pinned = plan["scope"]["pinned"]
        v = "4.33.1" if pinned else "4.34.1"
        require(not end["failed"] and not end["blocked"] and plan["source"] == source_map(pinned)
                and end["done"].keys() == plan["source"].keys(), "build scope")
        c, _ = read_runs({k: d / k for k in STAGES}, v)
        for k in ("kernel", "proof", "reference"):
            inputs = read(d / k / "plan.json")["inputs"]
            names = ["Reference"] if k == "reference" else ["Ulam", VERSIONS[v][0]]
            for m in names:
                require(sha(d / "build/lib" / (m + ".olean")) in inputs.values(), k + " " + m)
            if k != "reference" and pinned:
                require(plan["scope"]["external"][build["FC"]] in inputs.values(), "target object")
        for key in ("theorem_type", "controls", "predicate", "shared_name_list_sha256"):
            require(c[key] == saved[v][key], "new run " + key)
        for key in ("names_and_kinds_sha256", "proof_table_sha256", "reference_table_sha256"):
            require(c["inventory"][key] == saved[v]["inventory"][key], "new run " + key)
        print(v, "supplied runs agree with both recorded declaration tables.")
    print("Integrity checks passed. This command does not itself replay proof terms.")


if __name__ == "__main__":
    main()
