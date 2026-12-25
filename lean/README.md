# Lean formalization

Lean 4 (v4.36.0) with Mathlib, pinned in `lean-toolchain` and `lake-manifest.json`. The repository's [README](../README.md) lists, result by result, what is formalized and which hypotheses the formal statements take; this file only describes the layout.

- `SICompletion/Certificate.lean`, `Interpolation.lean`, `Converse.lean`, `ConverseLemmas.lean`: the certificate norm, the interpolation map and several deterministic steps of Section 5.
- `SICompletion/Resolvent.lean`, `BitAverage.lean`: the one-bit inverse formula (12) and exact identities for one row, averaged over its bit, used in the proof of (15).
- `SICompletion/Scalars.lean`, `BranchLemmas.lean`: the scalar functions (9), the identities (10) and the contraction (11).
- `SICompletion/PartialTrace.lean`, `LineSumLemmas.lean`, `CircleLemmas.lean`, `Weighted.lean`, `PropSix.lean`: Proposition 6, assuming the second formula of (15) and with the probability that the gap (8) fails left in the bound.
- `SICompletion/Bridge.lean`: the gap condition and the interpolation map in the real form of Section 5 agree with their complex forms in Section 3.
- `SICompletion/Walsh.lean`, `WalshExample.lean`: Appendix A.
- `SICompletion/Basic.lean`: imports from the library `mc_threshold` of [Kline, version 1.1.0](https://doi.org/10.5281/zenodo.25587756), which supplies the nuclear norm, its growth bound in the feasible directions and the uniqueness criterion.
- `SICompletionAudit.lean`: prints the axioms of every audited declaration.
- `scripts/build.sh TARGET`: the build used by CI; it fails on any warning and caps the saved log.
- `scripts/compare_statements.py`: a development check that compares theorem statements with a saved copy; CI does not run it.

The CI workflow is `../.github/workflows/lean.yml`.
