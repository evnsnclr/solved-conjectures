# Reproducing the proof

The exact target is [`Erdos364.erdos_364.variants.strong`](../lean/GapStrong.lean#L23-L29). Two complementary checks are available. The offline certificate checks the exported proof of this theorem and compares its type to a reference. The Lean build elaborates the sources and includes the additional results. See [the recorded checks](../results/erdos-364-strong/REVIEW.md) for evidence and limitations.

## Quick integrity check

From the root of the Git checkout, run `python3 -IB scripts/check_release.py` with Python 3.11 or newer. If you downloaded the four release files, append `--assets /path/to/downloads`. This compares the local sources, checked-in evidence and optional downloads with one another. It assumes you trust the checkout. The next section explains how to check the proof terms yourself.

## Offline proof check

The [v1.0.0 release](https://github.com/evnsnclr/erdos-364-strong/releases/tag/v1.0.0) includes an approximately 178 MB tar file. Its [checksum](SHA256SUMS) covers the complete archive. On a 64-bit Unix-like system, have Python 3.11 or newer, Rust, Cargo, a linker, tar and Zstandard available. The recorded check used Apple Silicon macOS with Rust and Cargo 1.94.0. Allow several GB of memory. Other platforms have not been tested here.

From a fresh directory, download the certificate or run the commands below. The checksum check uses `shasum`. On Linux, `sha256sum -c -` also works.

```sh
curl -fLO https://github.com/evnsnclr/erdos-364-strong/releases/download/v1.0.0/erdos-364-certificate.tar
echo "6cf41af0fb5b4ebd74cf392ef9915330c87f50011ffe77355d4d0b35c84caf51  erdos-364-certificate.tar" | shasum -a 256 -c -
tar -xf erdos-364-certificate.tar
cd erdos-364-certificate
```

Everything below works offline with those local tools. The archive supplies source for the checker, all 28 packages locked by Cargo, proof terms, literal comparison data, the note and a separate Lean source archive. There is no prebuilt checker or dependency on a Lean installation.

```sh
python3 -IB verify.py --hash-only
python3 -IB build_checker.py --build checker
python3 -IB verify.py --checker checker/target/release/nanoda_bin --out check
```

Use fresh output directories on repeats. Only the final command type-checks the proof. Successful completion gives zero exit status, a `PASS` verdict in `check/receipt.json`, **104,424 checked declarations**, 17,226 common declarations compared and two distinct negative controls. See [the recorded receipt](evidence/receipt.json). A new build can have a different executable hash.

[The verification script](../scripts/verify.py) checks the archive inputs and invokes [Nanoda](https://github.com/ammkrn/nanoda_lib/tree/7aa17cf6d5aca6a298db935f5a317076db2d1e25) on the decompressed proof. The configuration permits only `propext`, `Classical.choice` and `Quot.sound`. The [printer configuration](../scripts/config.json) hides proof bodies in the human-readable output. All theorem bodies are present in the checker input.

[The comparison](../scripts/terms.py) hashes the term structure of the actual type and the value of `Erdos364.expected`, keeping variable indices and constant names. The [reference](../scripts/Literal.lean) uses the public definitions and proposition, with the theorem changed to a definition. Its two negative controls change $k+2$ to $k+1$ and strict inequality to non-strict inequality. The test requires both to differ from the target. It also checks all shared declarations. The hash comparison ignores bound-variable labels, binder decoration and the dependency flag on let expressions. Comparison alone cannot prove a theorem.

## Lean source build

Use the [lean directory](../lean/) of a checkout or unpack the [source asset](https://github.com/evnsnclr/erdos-364-strong/releases/download/v1.0.0/erdos-364-strong-proof.tar.gz) and work inside `erdos-364-strong-proof`. Start in the directory containing `run.py`. The first step uses only Python.

```sh
python3 -IB run.py --verify-only
```

This checks the source manifest, the import plan and all 646 OpenAI file hashes against the recorded Git blob IDs and SHA-256 digests. Source hashes are relative to this copy of the manifest. The [upstream pin](sources.md#the-arithmetic-input) lets readers check provenance separately.

Use Lean 4.34.1 and Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`. With these dependencies compiled and available on `LEAN_PATH`, use the direct runner. This is the build path exercised for the project. The first command compiles all 646 upstream and 38 local modules. The second builds the separate single-file proof with the first command's upstream objects. Use a fresh directory for every build.

```sh
python3 -IB run.py --jobs 2 --build .direct
python3 -IB run.py --one-file --reuse-oai .direct --build .single
```

If starting with elan and no Mathlib checkout, this is the corresponding Lake setup recipe. It needs network access and disk space for the dependency cache. Run it **instead of** the two preceding compile commands. The publication checks used a preconfigured Mathlib cache.

```sh
lake update
lake exe cache get $(cat mathlib-inputs.txt)
lake env python3 -IB run.py --jobs 2 --build .direct
lake env python3 -IB run.py --one-file --reuse-oai .direct --build .single
```

In a memory-constrained environment, use `--jobs 1`. The log for each module is under the chosen build directory in `records/`. Inspect `GapStrong.log`, `GapCertified.log`, `MovingClosed.log` and `GapFullCheck.log` for the principal statements and axiom reports. The single-file proof and the modular proof declare the same target and should be built separately.

## Targeted Lean kernel replay

The following additional check uses the Git checkout. Work from `lean/` after the modular build. With a direct environment, use the following commands. With Lake, prefix the `bash` command with `lake env`.

```sh
mkdir .kernel
bash -c 'export LEAN_PATH="$PWD/.direct:$LEAN_PATH"
lean -j1 -DautoImplicit=false -DwarningAsError=true --run ../scripts/DependencyReplay.lean \
  GapStrong Erdos364.erdos_364.variants.strong final "$PWD/.kernel"'
```

The [audit driver](../scripts/DependencyReplay.lean) reads the imported declarations, traces the target's types and values and adds the structural support needed to reconstruct inductive declarations and recursors. It checks axiom identities, rejects unsafe, partial or unknown origins and requires the arithmetic theorem in the direct closure. It then replays the declarations in an empty Lean kernel environment at trust level zero. This checker is a tool outside the proof. It writes local paths to the modules inventory. See [the excerpt of the recorded replay](evidence/kernel.txt).

## Recreating the export

The [exporter](https://github.com/leanprover/lean4export/tree/076e8e57707e813375e8f9da8bf989799ace9680) was built with the project compiler. With its executable available as `lean4export` on the path, stay in `lean/` with the direct environment from above. In Bash run

```sh
set -eo pipefail
export LEAN_SYSROOT="$(lean --print-prefix)"
LEAN_PATH="$PWD/.single:$LEAN_PATH" lean4export OneFile -- Erdos364.erdos_364.variants.strong \
  | zstd -T1 -3 -q -o proof.ndjson.zst
mkdir .literal
cp ../scripts/Literal.lean .literal/
(
  cd .literal
  lean -j2 -DautoImplicit=false -o Literal.olean Literal.lean
  LEAN_PATH="$PWD:$LEAN_PATH" lean4export Literal -- Erdos364.expected \
    Erdos364.one_step_control Erdos364.nonstrict_control \
    | zstd -T1 -3 -q -o literal.ndjson.zst
)
```

The [export metadata](../scripts/spec.json) identifies the reference and proof streams. Compression versions and build environments may change bytes. A difference warrants investigation before attributing the recorded verdict to a new file. The project’s Rust check verifies the exact named data. As with any kernel replay, trust in the foundations, implementation, arithmetic primitives, exporter, input identification, local machine and toolchain remains necessary.

## Paper

From the [result directory](../results/erdos-364-strong/), run `latexmk -pdf -halt-on-error PowerfulGaps.tex` with a TeX installation including `newpx`. The PDF is explanatory material. The kernel checks the Lean formalization.
