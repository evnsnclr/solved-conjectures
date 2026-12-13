# Lean proof map

[Build instructions](../docs/verification.md#lean-source-build) · [Main theorem](GapStrong.lean) · [Single-file proof](OneFile.lean) · [Combined result](GapFullCheck.lean)

* [GapBase](GapBase.lean) supplies the powerful predicate and logarithmic bound. [GapFinish](GapFinish.lean) turns the latter into the strict inequality for every index.
* [GapMean](GapMean.lean) and [GapRad](GapRad.lean) supply the place sums and support estimates.
* [GapGenericData](GapGenericData.lean) and [GapGeneric](GapGeneric.lean) use one fixed system for both varying gaps. [GapPolynomial](GapPolynomial.lean) treats its zero set.
* [GapFixed](GapFixed.lean) uses three frames for each remaining ratio. [GapSlope](GapSlope.lean) handles binary zeros. [GapCases](GapCases.lean) combines the finite list.
* [GapApplication](GapApplication.lean) states the implication with its arithmetic input explicit. [GapStrong](GapStrong.lean) supplies the [upstream proof](OAI/NumberTheory/Vojta/Unbounded/LinearForms/Bounds.lean#L23-L25).
* [GapReference](GapReference.lean), [GapTransfer](GapTransfer.lean) and [GapCorrespondence](GapCorrespondence.lean) address the two enumerations and ordinary prime divisibility. [GapCertified](GapCertified.lean) proves the positive statements and collects the corollaries.
* [MovingClosed](MovingClosed.lean) contains the second proof by way of a uniform estimate for the integral quartic. [GapDegreeClosed](GapDegreeClosed.lean) isolates a specified exponent with a variable threshold.

The [manifest](SHA256SUMS) covers the Lean and build inputs. The README is navigation only. The [source inventory](closure.json) pins the included OpenAI files. See [NOTICE](../NOTICE) for credits and third-party licenses.
