# Tarski’s exponential function problem

[Proof](PROOF.md) · [Lean theorem](tarski/native/lean/Full.lean#L21-L23) · [Verification](VERIFY.md) · [Sources](SOURCES.md) · [BibTeX](CITATION.bib)

**Yes.** A single algorithm can decide whether any first-order sentence about the real ordered field with the full exponential function is true. Quantifiers range over all real numbers. The result allows arbitrary quantifier alternation and nested exponentials.

```lean
theorem tarski_exponential_function_problem :
    (Language.orderedExpField.completeTheory ℝ).IsDecidable
```

This is the [Left to Solve problem](https://lefttosolve.com/p/TarskiExponentialFunctionProblem.tarski_exponential_function_problem) in the [pinned Formal Conjectures language](tarski/upstream/target.lean#L70-L77). The [program corollary](tarski/program/Program.lean) gives one code that halts on every natural number, accepts precisely true sentence codes and rejects malformed inputs. The proof supplies no extracted executable or running-time bound.

## How the proof works

The [mathematical account](PROOF.md) starts with a question about a line meeting the exponential curve. To cover all sentences, the proof constructs a recursively enumerable theory and proves that its models agree with the real exponential field. Two key steps [rule out unbounded witnesses](tarski/lead/RealReflection.lean) and [bring regular solutions back to a smaller model](tarski/lead/TrueReflection.lean). Effective proof search then decides each sentence.

The proof establishes the Macintyre–Wilkie implication and discharges real Schanuel using [OpenAI’s complex Schanuel theorem](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1). The affirmative mathematical conclusion appears in OpenAI’s manuscript. This contribution formalizes the argument through the specified computability predicate, building on the work [credited here](SOURCES.md).

## Check the result

1. From this directory, run `shasum -a 256 -c SHA256SUMS` or `sha256sum -c SHA256SUMS` to check the files.
2. For the shortest proof check, use [Nanoda and the pinned MIT export](VERIFY.md#standalone-replay-on-lean-4341). The standalone extension completes the Lean 4.34.1 proof. The [transcript](tarski/root/evidence/printed.txt) shows the target and coding definitions.
3. To check the original environment, follow the [Lean 4.33.1 source build](VERIFY.md#native-source-build-on-lean-4331) and [original import comparison](VERIFY.md#comparison-with-the-unmodified-fc-import). The [application](tarski/native/literal/Literal.lean) takes its type directly from Formal Conjectures. The [dependency check](tarski/native/literal/evidence/rebuild/kernel.txt) excludes the admitted upstream results.

Lean and Nanoda checked the proofs. The only axioms used are `propext`, `Classical.choice` and `Quot.sound`. The checks establish local verification and statement correspondence. Compatibility with the Left to Solve submission checker remains unverified.

## Authorship and review

Evan Sinclair Smith directed this project with OpenAI Codex. Codex assisted with proof development, implementation, verification and exposition. A separate Codex reviewer examined the statements, mathematical arguments, proof exports and verification records. The reviewer had prior context and contributed feedback during development. External peer review and priority remain open. See [NOTICE](NOTICE) for contributions and licenses.
