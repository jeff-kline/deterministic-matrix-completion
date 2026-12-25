# Cold statement-fidelity review of the Lean formalization

A process-separated AI reviewer (fresh context, same platform) compared the 64 theorems audited at commit a3563a7, and the definitions they use, with the paper. The review is dated 25 December 2026. It is saved here from the reviewer's hand-back, unchanged except for the omission of the closing paragraph on what the reviewer's environment contained. It is not an independent expert review.

**What was done with the findings.** Commit 95b6a62 applies all ten should-fix items and the docstring findings. Three statements changed, each only by dropping something unused: `kernel_sq` and `interpMap_eq_resF` lost instance arguments, and `prop6_instance` lost the hypothesis `p ≤ 1`. Two statements were added after the review, `erasureGap_exFrame_zero` and `recovery_exFrame`. They show in dimension two that the gap and the hypotheses of `unique_of_certNorm_lt_one` can hold. The CI build of 95b6a62 passed ([run 51799747306](https://github.com/jeff-kline/deterministic-matrix-completion/actions/runs/51799747306)) with 67 axiom lines, all `propext`, `Classical.choice` and `Quot.sound`. The proposed table cells were starting points; the README has the final ones.

---

## Verdict: CLEAN WITH MINOR ITEMS

All 64 audited statements are true as stated. No statement has contradictory hypotheses, and no constant or sign is wrong. The main theorem on Proposition 6 assumes (15) in the form the paper's proof supplies. The defects are in prose about the Lean code, plus three leftovers. Items 1–3 below should be fixed before release, because a reader would take them as claims about what is proved.

How I checked:
- I compared every statement with the paper text by hand.
- I checked these numerically on small matrices: (10), (11) at z = 1, (12), the second-moment identities, both row identities, the squared kernel, `weighted_instance`, the Proposition 6 bound by exact enumeration on 4 cells, and the t = 2 Walsh example.
- Nothing was compiled, so the replacement code below is untested.

## Must-fix
None.

## Should-fix

1. **`Weighted.lean`, module header.** "`prop6_of_approx` is Proposition 6 **assuming the second formula of (15)**" is OVERSTATED. That theorem bounds only the average restricted to the gap event. It also takes the bounds on `u`, `ℓ` and the contraction (11) as hypotheses. Replace with:
   > `prop6_of_approx` is the bound (7) for the average restricted to the gap event. It assumes the second formula of (15), and it takes the bounds on `u`, `ℓ` and the contraction (11) as hypotheses. `SICompletion.PropSix` removes the last assumptions and restores the masks without the gap. No probabilistic estimate is proved here.

2. **`PropSix.lean`, module header.** It names (15) as the only missing input, but (7) also needs the gap (8) to fail with probability O_K(n^{-K}). Append:
   > The bound also contains the probability that the gap (8) fails, as an explicit term. That this probability is small is not proved here. In the paper `ε = O(n^{-1-δ})`, so `n ε = O(n^{-δ})`.

3. **`Converse.lean`, module header, first sentence.** "The subgradients … are `S + D`" is OVERSTATED relative to this file. `subgradient_structure` proves one inclusion, in dual form, and no subgradient is defined. The other inclusion is in the imported library (`opNorm_polarFactor_add_le`, `gr_frobInner_polar_lowRank`). Replace with:
   > A contraction `W` with `⟨W, X⟩ = ∑ σ_k` (by duality, a subgradient of the nuclear norm at `X = U diag(σ) Vᵀ`, `σ` positive) is `S + D` with `D` a normal contraction. The reverse inclusion is in the imported library.

   Line 11 of this header also needs rewrapping.

4. **`BitAverage.lean`, header and `bit_average_second` docstring.** "the first row equation (16)" is MISDESCRIBED. (16) is the equation for row `i`, not for the first row. Write "the row equation (16)" in both places.

5. **`Weighted.lean`, `kernel_sq`.** Delete the comment "the frozen statement keeps the `Fintype` instances of the section" and the line `have _ := Fintype.card N + Fintype.card N'`. Put `omit [Fintype N] [Fintype N'] in` before the docstring.

6. **`Weighted.lean`, `prop6_instance`.** The hypothesis `hp1 : p ≤ 1` is superfluous. Remove it, the "frozen statement" comment and `have _ := hp1`.

7. **`Bridge.lean`, `interpMap_eq_resF`.** Replace `set_option linter.unusedSectionVars false in` by `omit [DecidableEq K] in`, as the neighbouring lemmas do.

8. **`Scalars.lean`, `contraction_at_one`.** "At radius one" is OVERSTATED. The statement concerns only `u₁`, that is z = 1. The paper reaches the rest of the circle through |u(z)| ≤ u(|z|), which is not stated in Lean. Write "At `z = 1`:". `uniform_branch` does cover the whole disk.

9. **`Certificate.lean`, `unique_of_certNorm_lt_one`.** "The deterministic half of the recovery statement" is OVERSTATED. Write "The deterministic step of the recovery statement".

10. **`PropSix.lean`, `prop6_assuming_second_moment` docstring.** "both partial traces … are at most" omits the norm, and `n` is undefined for rectangular `N × N'`. Write:
    > the norms of both partial traces … are at most `C R^{-2j} (L(d) + n ε)`, with `n` the larger dimension, plus the cost `n' ‖d‖_∞ P(gap fails)`, with `n'` the dimension of the traced index

## Per-theorem table

"Instance" says whether Lean shows that the hypotheses can hold together.

| Declarations | Paper | Outcome and exact difference | Instance |
|---|---|---|---|
| `certNorm_mono` | §5, "A certificate works on every smaller set" | EQUAL | none needed |
| `certNorm_lt_iff` | implicit in the definition of C | NOT IN PAPER as a statement | none needed |
| `nucNorm_growth` | §5, derivative ≥ (1−‖Z‖)‖BY‖_* and ‖BY‖_F² ≥ g‖Y‖_F² | STRONGER: finite increment, σ ≥ 0, ‖Z‖ ≤ 1, any g. The formula for the directional derivative is not stated | C < 1 at `certNorm_exFrame_zero`; the gap there is not stated in Lean (it holds with g = 256/625) |
| `unique_of_certNorm_lt_one` | §5, uniqueness when C < 1 | EQUAL (σ ≥ 0 allowed) | as above |
| `exists_certificate_of_certNorm_le_one` | not stated | NOT IN PAPER | yes, `certNorm_exFrame_zero` |
| `subgradient_structure` | §5, "subgradients … are S+D₁" | WEAKER: one inclusion, dual form | W = S, trivial |
| `minimizer_iff_certNorm_le_one` | §5 | STRONGER: an equivalence that includes C = 1, with no gap assumed | yes, both `exFrame` values |
| `not_minimizer_of_one_lt_certNorm` | §5, case C > 1 | EQUAL | yes, `certNorm_exFrame_one` |
| `exFrame_orthonormal`, `certNorm_exFrame_zero`, `certNorm_exFrame_one` | — | NOT IN PAPER; 9/16 and 16/9 rechecked | are instances |
| `mulVec_cellB` | §3, B = P⊗Q in row order | EQUAL | none needed |
| `interpMap_spec` | §5, BL = L and ML = M | EQUAL, plus invertibility | small gaps are easy; none stated |
| `interpMap_norm` | §§4–5, ‖L‖ = O(1) | STRONGER: ‖L‖² ≤ 1/g | same |
| `thinned_certificate` | §5, Δ cancels r on retained cells | STRONGER: any θ ≠ 1, real τ | same |
| `certNorm_lt_of_pilot`, `recovery_of_pilot` | §5, norm step and conclusion | EQUAL for the deterministic step | same |
| `erasureGap_iff_hasGap` | (8), two readings | EQUAL for g ≤ 1; the paper's g is below 1 | none needed |
| `interpMap_eq_resF` | §4, T_inv = BF(1)1_𝒢 | EQUAL without the indicator | none needed |
| `resA_eq` | definition of A(z) | EQUAL when invertible | gap, via `isUnit_of_gap` |
| `forced_bit` | (12) and ℓ_i⁻¹ = 1−z(H+zHF⁰H)_{ii} | EQUAL | same |
| `isUnit_of_gap` | §3.1, F and A on 𝒢 | WEAKER: existence only, no uniform bound. Also covers sub-masks | `prop6_instance` has the gap |
| `forced_bit_second_moment` | display before (16) | EQUAL | same |
| `bernE_const`, `bernE_condition` | implicit averaging | NOT IN PAPER as statements | none needed |
| `bit_average_first` | §3.3, E(F−λA)_{i:} | EQUAL as a per-mask identity; expectation not taken | `scalar_identities` supplies ℓ₀ |
| `bit_average_second` | (16) | WEAKER than (16): exact identity with the error term written out, no error bound | same |
| `second_moment_solution` | §3.3, last step to (15) | EQUAL; error λ⁻¹ f·Err rechecked | none needed |
| `scalar_identities`, `scalar_resolvent` | (10) | EQUAL together, all five identities, plus nonvanishing facts | `uniform_branch` |
| `contraction_at_one` | §3.1, value at u₁ | WEAKER: z = 1 only | none needed |
| `uniform_branch` | (9), (11) | EQUAL for (11) and the denominator bounds. Not stated: analyticity of the branch, |u(z)| ≤ u(|z|) | none needed |
| `pTr_vec`, `pTr_posSemidef` | §3, 𝒯(xyᵀ), positive map | EQUAL | none needed |
| `pTr_norm_le` | §3, "has norm n" | WEAKER: ≤ n, the only direction used | none needed |
| `pTr₁_compress_diagonal`, `pTr₂_compress_diagonal` | proof of Prop. 6 | EQUAL | projections |
| `pTr_compress_diagonal_norm_le` | same | STRONGER: any sign of v | projections |
| `kernel_sq` | proof of Prop. 6, squared kernel | EQUAL, with D₀ explicit; its O(n^{-1/2+o(1)}) size not stated | none needed |
| `lineSum_contraction` | proof of Prop. 6, maximizing line | EQUAL, with explicit constants | covered by `weighted_instance` |
| `weighted_second_moment_bound` | L(y) ≤ CL(d)+…, compression by B | EQUAL, non-asymptotic form | yes, `weighted_instance` (u ≠ 0) |
| `weighted_instance`, `prop6_instance` | — | NOT IN PAPER; both rechecked | are instances |
| `coefficient_bound_of_circle₁`, `coefficient_bound_of_circle₂` | averaging over the circle | WEAKER than the display: bounds each coefficient, not the integral identity. Sufficient for (7) | trivial |
| `prop6_of_approx` | (7) on 𝒢 | Conditional on (15), the bounds on u, ℓ, and (11) | yes, but degenerate (H = 0, q = 1, u = 0) |
| `restore_off_gap` | end of proof of Prop. 6 | EQUAL, explicit cost | none needed |
| `prop6_assuming_second_moment` | Prop. 6, (7) | Conditional on (15), with the probability that (8) fails left in the bound. STRONGER in scope: rectangular cells, any projections with diagonal near √q, any d ≥ 0 | none in Lean; see below |
| `sgn_one`, `walsh_orthogonal`, `basisA_orthogonal`, `basisA_mul_transpose_entry`, `basisA_entry` | App. A | EQUAL | `isUnit_walshD_sub` |
| `frame_orthonormal`, `frame_mul_transpose`, `frame_centered_projection` | App. A | EQUAL | yes |
| `card_exampleIndex`, `isUnit_walshC`, `isUnit_one_sub_walshC`, `isUnit_walshD_sub` | App. A | EQUAL | none needed |
| `explicit_strongly_incoherent` | App. A | EQUAL for UVᵀ. WEAKER for the projections: ≤ 1/√(2n) instead of zero blocks and exact magnitudes, which follow from the lemmas above | is an instance |
| `sqrt_rank_div_dim`, `explicit_strong_incoherence_mu_one`, `explicit_example_thirtyTwo` | — | NOT IN PAPER; correct consequences | are instances |

### Is (15) assumed in the right form? Yes.

- **Average:** `gapY` sets the resolvent to zero off the gap event, which is the paper's convention in §3.1.
- **Vector y:** it is the diagonal of the same truncated average.
- **Error norm:** operator norm, as in O_op.
- **Circle:** the hypothesis is required at every |z| = R. The paper proves (15) uniformly on |z| = R_*, and any radius in (1, R) is allowed there. Lean's R₀ depends only on p, q₀, q₁ and g, and the theorem holds for every R in (1, R₀], so a common radius exists.
- **Quantifiers:** R₀, κ₀ and C are chosen before q, R, the dimensions, P, Q, d and ε. The constants are therefore uniform in the dimension.
- **Main term:** `fMat` uses the right-hand form of f in (10), and `scalar_resolvent` proves the two forms equal.

To recover (7), take q₀ < (1−a)² < q₁ around the limit, ε = O(n^{-1-δ}), and P(gap fails) = O_K(n^{-K}).

**Vacuity of the main theorem.** The hypothesis on (15) always holds for some finite ε, because both sides are bounded on the circle. The scalar hypotheses are derived in its proof. `halfProj` with q = 1/4 and p < 1/4 meets the conditions on P and Q. So the theorem is not vacuous. What no Lean statement shows is that nε can be small, which is the content of (15).

## Definitions table

| Lean | Paper | Result |
|---|---|---|
| `IsCertificate`, `certNorm` | C, inf ∅ = +∞ | EQUAL; value in [0,∞], `E` is the erased set |
| `IsCompletionMinimizer`, `IsUniqueCompletionMinimizer` | program of Theorem 1 | EQUAL; Y agrees with X off `E` |
| `ErasureGap` / `HasGap` | (8) | equivalent for g ≤ 1; they differ only for empty `I` and g > 1 |
| `cellVec`, `cellB`, `cellH`, `cellMask` | row-order cells, B, H, M | EQUAL |
| `interpMap`, `interpCol` | L, L_i | EQUAL on 𝒢; the paper sets L = 0 off 𝒢, Lean does not |
| `tiltRepair` (library) | Δ | EQUAL; summed over `I`, where r is supported |
| `opNorm`, `nucNorm`, `frobInner`, `frobNorm`, `lowRank`, `polarFactor`, `normalProj`, `SupportedOn` (library) | ‖·‖, ‖·‖_*, trace pairing, X, S, B | EQUAL |
| `mask`, `resA`, `resF`, `secY`, `cdiag` | M, A(z), F(z), Y, D | EQUAL when invertible. A singular inverse is 0, and every statement that needs invertibility assumes it. Transpose and adjoint are used where the paper uses them |
| `bernW`, `bernE` | Bernoulli erasures | EQUAL; any real p |
| `gapE`, `gapY`, `avgT`, `gapFail` | truncated and full averages, P(𝒢ᶜ) | EQUAL; T_j is real, so ᴴ is ᵀ |
| `branchLam`, `branchEll`, `BranchEq` | (9) | EQUAL; ℓ = 0 when 1−ρu = 0, excluded where used |
| `fMat`, `mainY`, `kerD` | f, main term of (15), D₀ | EQUAL; D₀ rechecked |
| `pTr₁`, `pTr₂`, `reshape`, `lineSum` | 𝒯, L(·) | EQUAL; `lineSum` is 0 on empty types |
| `walsh`, `phase`, `basisA`, `frame`, `walshC`, `walshD`, `walshU`, `walshV` | App. A | EQUAL; t = 2·card T′, empty T′ outside the paper's family |

## Coverage map: numbered results

| Result | Declarations | Proposed cell |
|---|---|---|
| Theorem 1 | `nucNorm_growth`, `unique_of_certNorm_lt_one`, `subgradient_structure`, `exists_certificate_of_certNorm_le_one`, `minimizer_iff_certNorm_le_one`, `not_minimizer_of_one_lt_certNorm`, `recovery_of_pilot`, three `exFrame` statements | `partial: unique recovery when C < 1 and the gap holds; X not a minimizer when C > 1` |
| Theorem 2 | `certNorm_mono`, `certNorm_lt_iff`, `mulVec_cellB`, `interpMap_spec`, `interpMap_norm`, `thinned_certificate`, `certNorm_lt_of_pilot`, `erasureGap_iff_hasGap`, `interpMap_eq_resF` | `partial: the interpolation map, the thinned certificate and its norm step` |
| Lemma 3 | none | `no` |
| Lemma 4 | none | `no` |
| Proposition 5 | none | `no` |
| Proposition 6 | `prop6_assuming_second_moment`, `prop6_of_approx`, `restore_off_gap`, `weighted_second_moment_bound`, `lineSum_contraction`, `kernel_sq`, both `coefficient_bound_of_circle`, all `pTr` theorems, `scalar_identities`, `scalar_resolvent`, `contraction_at_one`, `uniform_branch`, `resA_eq`, `isUnit_of_gap`, `forced_bit`, `forced_bit_second_moment`, `bernE_const`, `bernE_condition`, `bit_average_first`, `bit_average_second`, `second_moment_solution`, two instances | `yes, assuming the second formula of (15) and that the gap (8) fails with probability O_K(n^{-K})` |
| Lemma 7 | `forced_bit`, `scalar_identities`, `uniform_branch`, `isUnit_of_gap`, `bernE_condition`, `bit_average_first` (times H, it gives the mean identity) | `partial: the formulas (10) and (12) used in its proof` |
| Proposition 8 | `interpMap_eq_resF`, `interpMap_norm`, `forced_bit`, `pTr_vec`, `pTr_posSemidef`, `pTr_norm_le`; Proposition 6 only conditionally | `partial: the bound for L on the gap, the one-bit formula (12) at z = 1, and the norm bound for partial traces` |

Not formalized, for the `partial` and conditional cells:
- **Theorem 1:** both sampling models, the threshold b₁, every probability statement, the gap with high probability, and C below or above 1 with high probability.
- **Theorem 2:** convergence in probability, the curve b_c with its continuity and monotonicity, the lower side, the divergence for b ≤ a(2−a), the bound on E‖Δ‖, and the coupling.
- **Proposition 6:** the proof of (15), and the probability in (8).
- **Lemma 7:** the entry estimate in any form, (13), (14), the moment argument, the union bound, and the three-circles step.
- **Proposition 8:** the expectation bound (17), the Hölder step (18), the tail, (19), and the concentration.

## Coverage map: numbered displays

| Display | Status |
|---|---|
| (1) | Not defined as a hypothesis. Only the diagonal closeness of P, Q enters Proposition 6. The example satisfies it |
| (2), (3), (4), (5), (6) | no |
| (7) | assuming (15) and (8), as above |
| (8) | defined in two equivalent forms; probability not proved |
| (9), (10), (11) | yes |
| (12) | yes |
| (13), (14) | no |
| (15) | partial: exact row identities and the final algebraic step; no error estimate, no matrix-level assembly |
| (16) | partial: exact identity with its error written out; no bound |
| (17), (18), (19) | no |

Unnumbered material: Appendix A is covered in full. The positive semidefinite example with rank 3n/4 and the block-of-ones example in Section 1 are not formalized.

## Docstring findings beyond the should-fix list

I found no wrong theorem, section or equation number.

- `Weighted.lean`, `coefficient_bound_of_circle₁`: AMBIGUOUS. "a bound for the average … on the circle" can be read as an average over the circle, which is what the paper takes. Write "a bound, at every point of the circle, for the partial trace of the average over masks".
- `Scalars.lean`, `scalar_identities`: MISDESCRIBED slightly. "The identities (10)" omits that f is in `scalar_resolvent`, and p(1−λ)ℓ = (1−p)λ comes from Section 3.3. Write "The scalar identities of (10), and `p(1-λ)ℓ = (1-p)λ` of Section 3.3".
- `Scalars.lean`, `uniform_branch`: OVERSTATED slightly. It gives, for each z, the unique root in a disk. That these roots form the analytic branch at zero is not stated.
- `Certificate.lean`, header: "the form in which the gap event (8) is used" should end with "in Section 5".
- `Basic.lean`: "Every file of the project is a module" is false for the audit file. Write "Every file in `SICompletion/`".
- Undefined symbols:
  - `a` in `bit_average_first` (add "`a = A⁰_{i:}`");
  - `a`, `ā`, `ℓ`, `ℓ₀`, `Y¹` in `bit_average_second`;
  - `a`, `ℓ` in `forced_bit_second_moment`;
  - `n` in `prop6C₂` and `prop6_of_approx`;
  - `v_k`, `u_k` in `a_col`;
  - `𝒦` in a proof comment of `minimizer_iff_certNorm_le_one`.
- `scripts/compare_statements.py` compares with a "frozen" copy that contains `sorry`. CI does not use it. Remove it or explain it.

## What I did not check

- Proof scripts, except the passages with leftovers and the proof of the main Proposition 6 theorem. I took the CI result and the axiom report as given.
- The 97 unaudited helper lemmas, beyond reading their statements for context.
- Whether the paper's proofs are correct, including whether its proof of (15) is valid. I checked only that Lean's hypothesis has the form the proof claims.
- Cited sources. In particular, the Candès–Tao bound μ√k/n was compared only with the paper's description of it.
- The pinned library's proofs. Its locked commit does match the tag v1.1.0.

