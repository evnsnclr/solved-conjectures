# Offline certificate for Erdős 364 strong

The target is the strict inequality $n_{k+2}-n_k>n_k^c$ with one positive real $c$ and every index $k$. See [the project](https://github.com/evnsnclr/erdos-364-strong) and its [verification guide](https://github.com/evnsnclr/erdos-364-strong/blob/main/docs/verification.md).

The files in the Git checkout are the inspectable checker scripts. **Execute them inside the extracted release asset**, which also contains the proof terms, the literal comparison data, the checker source and its locked dependencies. Use Python 3.11 or later with assertions enabled, Rust, Cargo, a working linker and `zstd` on a 64-bit Unix-like machine. The recorded replay used macOS on Apple Silicon. No Lean installation or network access is needed for this replay.

```sh
python3 -IB verify.py --hash-only
python3 -IB build_checker.py --build checker
python3 -IB verify.py --checker checker/target/release/nanoda_bin --out check
```

The first command checks integrity only. The second builds the pinned [Nanoda](https://github.com/ammkrn/nanoda_lib/tree/7aa17cf6d5aca6a298db935f5a317076db2d1e25) from source with the 28 locked crates in offline mode. The third submits the complete decompressed terms to that local Rust checker, compares the indexed type with `Erdos364.expected` and checks the two changed controls in `Literal.lean`. Use fresh output paths for any repeat. A successful replay exits zero and creates `check/receipt.json`. It takes several minutes and may require several GB of memory.

The formal convention prepends zero to the positive powerful numbers. Its initial inequality is automatic. Only `propext`, `Classical.choice` and `Quot.sound` are allowed. The arithmetic theorem `uniformFormsBound` occurs with its proof. The checker consumes proof bodies. In `printed.txt`, underscores abbreviate the displayed bodies. The statement comparison keeps constant names, expression structure and variable indices and ignores bound-variable labels and binder decorations. Both proof and reference data depend on export fidelity and statement identification. File hashes identify the release contents without authenticating the publisher or certifying a mathematical claim.

The certificate checks the indexed theorem in `OneFile.lean`. To rebuild from Lean, unpack `erdos-364-strong-proof.tar.gz` and use the [source instructions](https://github.com/evnsnclr/erdos-364-strong/blob/main/docs/verification.md). The modular source also treats arbitrary positive triples, the split moving quartic and the eventual exponent. The offline check does not verify those separate results.
