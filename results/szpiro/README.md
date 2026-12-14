# Szpiro’s discriminant inequality over the rationals

**Verified corollary** · [Proof](PROOF.md) · [Lean theorem](lean/Root.lean#L78-L80) · [Verification](VERIFY.md) · [Sources](SOURCES.md) · [Review](REVIEW.md)

For every $\varepsilon>0$ there is a constant $C(\varepsilon)>0$ such that every nonsingular integral Weierstrass equation minimal at every prime satisfies

$$
|\Delta| \le C(\varepsilon) N^{6+\varepsilon}.
$$

The [Left to Solve statement](https://github.com/lefttosolve2/open-math-agents/blob/2c7498d1b0883f7ed84e574669756e58e53cd50f/statements/wp-szpiro-s-conjecture.lean#L19-L32) counts each bad prime once for multiplicative reduction and twice for additive reduction. The proof uses this exact [definition of $N$](lean/Conductor.lean). For the usual conductor $f$, the classical comparison $N\mid f\mid 1728N$ gives the same bound with $f$ in place of $N$. The [conductor comparison](CORRESPONDENCE.md) is separate from the Lean theorem.

## From abc to the discriminant

The identity $c_4^3-c_6^2=1728\Delta$ suggests applying abc. The three terms can have a large common divisor. Dividing it out makes abc applicable, but the proof must recover its size uniformly over all curves.

The [local argument](lean/Minimal.lean) uses minimality to rule out simultaneous divisibility by sufficiently high fourth and sixth powers. It works at 2 and 3 as well. This yields a [divisibility estimate](lean/Content.lean) that controls the common divisor together with the radical of the reduced triple. A separate argument handles vanishing invariants.

The proof follows Hindry’s argument as presented by [Oesterlé](https://www.numdam.org/article/SB_1987-1988__30__165_0.pdf#page=7) and uses [OpenAI’s proved integer abc inequality](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ABC/Main.lean#L46-L57). The common-divisor argument adapts ideas from [Sigurd Høystad’s related Lean proof](https://github.com/saasom/effective-rational-szpiro/tree/1e71d9d0f30926a18f1fe5f912f6c5966a064db8) to the local minimality and conductor used here.

## Verification

Lean 4.34.1 replayed 102,075 declarations in an empty kernel. [Nanoda](nanoda.txt) checked the same number. The only axioms were `propext`, `Classical.choice` and `Quot.sound`. A separate export of the target matched the entire theorem type and all 26,068 reference dependencies. The [verification guide](VERIFY.md) includes reproduction commands, the initial comparison discrepancy and the limits of the checks.

This is a standalone proof. The inspected Left to Solve environment uses a different toolchain and excludes the required import. No platform submission, external peer review or priority claim is implied.

Evan Sinclair Smith directed this work with OpenAI Codex. The collection acknowledges research assistance from OpenAI Codex and Anthropic Claude Code. See the [credits](NOTICE) for the statement, proof contributors and dependencies.

## How to cite

[Download BibTeX](CITATION.bib). Please also credit the sources above.

```bibtex
@misc{smith2026szpiro,
  author       = {Evan Sinclair Smith},
  title        = {{Szpiro}'s discriminant inequality over the rationals},
  year         = {2026},
  howpublished = {Solved Conjectures},
  url          = {https://github.com/evnsnclr/solved-conjectures/tree/main/results/szpiro},
  note         = {Verified corollary of the integer abc theorem in {Lean}}
}
```
