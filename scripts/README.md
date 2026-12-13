# Checking the strong variant of Erdős 364

The [proof](https://github.com/evnsnclr/solved-conjectures/tree/v1.1.1/results/erdos-364-strong) gives one $c>0$ such that $n_{k+2}-n_k>n_k^c$ for every index $k$ of the sequence of powerful numbers.

## Offline check

Download and extract [erdos-364-certificate.tar](https://github.com/evnsnclr/solved-conjectures/releases/download/v1.1.1/erdos-364-certificate.tar). Run these commands in the extracted directory. You need Python 3.11 or newer, Rust, Cargo, a linker and `zstd`. The check can run offline without Lean.

```sh
python3 -IB verify.py --hash-only
python3 -IB build_checker.py --build checker
python3 -IB verify.py --checker checker/target/release/nanoda_bin --out check
```

The first command checks the files. The second builds [Nanoda](https://github.com/ammkrn/nanoda_lib/tree/7aa17cf6d5aca6a298db935f5a317076db2d1e25) from the bundled sources. The last command checks the proof terms and compares the theorem with the reference in `Literal.lean`. It also tests two altered statements. Look for `PASS` in `check/receipt.json`. Use fresh output directories when repeating the check.

The replay checks the indexed theorem in `OneFile.lean`, including the proof of `uniformFormsBound`. It allows `propext`, `Classical.choice` and `Quot.sound`. The pretty printer abbreviates proof bodies with underscores after checking. The comparison ignores bound-variable names, binder decorations and the dependency flag on let expressions.

See the [verification guide](https://github.com/evnsnclr/solved-conjectures/blob/v1.1.1/docs/verification.md) for the Lean build, the extra results and the assumptions behind these checks. The file `erdos-364-strong.bib` cites this result.
