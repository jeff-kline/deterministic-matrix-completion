# Cold check of the Lean prose

A process-separated AI reviewer (fresh context, not blind, same platform) checked the sentences and table cells that describe the Lean formalization against the Lean source, in three rounds on 25 December 2026. Rounds 1 and 2 covered the README section, `lean/README.md` and the comments changed after the statement review. Round 3 covered the abstract, the paper's section, the release records and one changed line of `lean/README.md`. Each round is saved from the reviewer's hand-back, unchanged except for the omission, in rounds 1 and 2, of one remark on what the reviewer's environment contained. It is not an independent expert review.

Verdict: CLEAN WITH MINOR ITEMS (round 3; no round found a must-fix item, and every item is resolved as described below).

**What was done with the findings.** Round 1 checked commit 95b6a62 and asked for nine changes. All were applied, the comment changes in commit 502953a, whose CI build passed ([run 51800847052](https://github.com/jeff-kline/deterministic-matrix-completion/actions/runs/51800847052)). Round 2 found all nine resolved and asked for one more, a uniformity condition in the note on Proposition 6. Round 3 asked for two changes in the paper and two in `audit/README.md`. The changes of rounds 2 and 3 were applied in the reviewer's words and were not checked again.

SHA-256 of the files with the final wording, as tagged in v1.0.0:

- `README.md`: `fc7afb280f857804584b510764fcf9ae6af475920ddee2011b9b54db23adee93`
- `lean/README.md`: `045b7106e23bb789b18ff0023d6f1c04c1ce56cc149322e9db792719c98f2882`
- `paper/main.tex`: `f29c828eec177e72b9ad40b741d4c4f8f1f9126b4e19ea59604ad63da109f266`
- `paper/closing.tex`: `a4cf3b766f353ff4779f0e6ef201fb59520c671a0dfe0dada473235b10380599`
- `VERIFICATION.md`: `c4c727d69193cb9119e9b691f7f9e90707d0db66b821a020749ad3d50fdb3eb6`
- `ADMISSION.md`: `f323af38aff7bd22c8e384c6dc7e0bec2700071467edc12aec435d0d0ccf2c7a`
- `audit/README.md`: `6ee4fb0ca1789b0ea07987ea87be655c8734a6d02bb54359e557109fe36f30b0`
- `audit/P1-SEARCH-LOG.md`: `27dc25b97dc0df2a42bd048bdcaf1ab9439ced3f8db7a5d58dbce17c58bce147`

## Round 1

Round 1 verdict: CLEAN WITH MINOR ITEMS

Every declaration named in the texts exists and is in the audit list. No table cell claims a result that Lean does not support. All section, equation and lemma numbers match the PDF text. The items below are omitted hypotheses, unnamed gaps and unclear wording.

### MUST-FIX

None.

### SHOULD-FIX (most important first)

**1. README, Proposition 6 bullet: hypotheses and one unformalized identification are missing.**
Quoted: "`prop6_assuming_second_moment` assumes that the second formula of (15) holds on a circle … both proved in the paper, this is (7)."
- In `prop6_assuming_second_moment`, u(z) is the root of (9) of smallest modulus. The paper's (15) uses the branch at zero. The two agree by an elementary argument, but Lean does not prove it. The `uniform_branch` docstring says so; the README does not. The "assuming" cell depends on this input.
- Also omitted: p < q₀ ≤ q ≤ q₁ < 1, diagonal entries of P and Q within κ₀ of √q, d ≥ 0, and 1 < R ≤ R₀.
- "Both partial traces" does not say of what.
- The paper derives the gap probability from Blanchi's theorem; "proved in the paper" hides this.

Replacement:
> `prop6_assuming_second_moment` takes projections $P,Q$ whose diagonal entries are close to $\sqrt q$, with $p<q<1$, weights $d\ge0$, and a circle $\lvert z\rvert=R$ with $R>1$ close to one. It assumes that the second formula of (15) holds on this circle with error at most $\varepsilon$ in operator norm. It bounds the norms of both partial traces of $\mathbb E\,T_jDT_j^\top$ by $CR^{-2j}(L(d)+n\varepsilon)$ plus $n\lVert d\rVert_\infty$ times the probability that the gap (8) fails, with $C$ independent of $n$. The first two bounds of (1) give the condition on $P,Q$ for all large $n$. With the error $O(n^{-1-\delta})$ in (15), proved in the paper, and the probability $O_K(n^{-K})$ in (8), which the paper derives from Blanchi's theorem, this is (7).

Replace the end of the bullet by:
> Not formalized: the error estimates in the proof of (15), the probability of the gap, and that the root $u(z)$ of smallest modulus used in Lean is the branch at zero of (9).

In the same bullet, change "the scalar facts (9)–(11)" to "the formulas (9)–(11)", because `scalar_resolvent` is a matrix identity.

**2. README, Theorems 1 and 2 bullet: "normal matrix", the role of `thinned_certificate`, and the example.**
Quoted: "`thinned_certificate`, … start from a normal matrix $Z_0$ with $\lVert Z_0\rVert\le c'$ and a gap…" and "`recovery_exFrame` is a $2\times2$ example."
- Without the paper's definition, "normal matrix" will be read as $ZZ^\top=Z^\top Z$.
- `thinned_certificate` has no norm hypothesis, and what it proves is never stated.
- `recovery_exFrame` is an instance of `unique_of_certNorm_lt_one`, not of the theorems named just before it. The last bullet mentions `unique_of_certNorm_lt_one` without explaining it.

Replacement for these sentences and the two between them:
> `thinned_certificate`, `certNorm_lt_of_pilot` and `recovery_of_pilot` start from a matrix $Z_0$ with $BZ_0=Z_0$ and a gap on the initial erasures. With the correction $\Delta$ of Section 5, $Z_0+\Delta$ satisfies the certificate equations exactly on the retained erasures. If $\lVert Z_0\rVert\le c'$ and $\lVert\Delta\rVert<c-c'$, then $C<c$ on the retained erasures. If $\lVert Z_0\rVert\le c'$ and $\lVert\Delta\rVert<1-c'$, then $X$ is the unique minimizer for every erased set inside the retained erasures. `unique_of_certNorm_lt_one` is the criterion behind this: $C<1$ and a gap on the erased set give unique recovery. `recovery_exFrame` applies it to a $2\times2$ example with one erased entry.

**3. Same bullet, "Not formalized" list is incomplete.**
Section 5 gets C > c from (4) "and compactness", and inverts the curve (2). Lean has the compactness step only for c = 1 (`exists_certificate_of_certNorm_le_one`). Also, Δ is given by a formula; what is unproved is its size.

Replacement:
> Not formalized: that a suitable $Z_0$ exists and $\Delta$ is this small with probability tending to one, the probability of the gap, the curve (2) and its inverse, the limit (4) and the lower bounds on $C$ that follow from it, and the coupling of the erasures with the requested sample.

**4. README, Lemma 7 and Proposition 8 bullet: (10) is not mentioned, though the Lemma 7 cell points here for it.**
Its declarations appear only under Proposition 6. `forced_bit` assumes that both inverses exist. $L$ is undefined and clashes with $L(d)$ in the bullet above.

Replacement for the first two sentences:
> The formulas (10) are proved by `scalar_identities` and `scalar_resolvent`, as listed under Proposition 6. `forced_bit` proves the one-bit inverse formula (12), which both proofs use, whenever both inverses exist. `interpMap_norm` proves $\lVert L\rVert^2\le1/g$ on the gap event for the interpolation map $L$ of Section 5, and `pTr_norm_le` bounds the partial traces by $n$ times the operator norm.

**5. README, "Earlier formalizations": one overstatement, one unclear phrase, one omission.**
- Quoted: "These cover … `unique_of_certNorm_lt_one` here." The DeepMind theorem assumes `0 < σ k`; ours allows `0 ≤ σ k`. Replace "These cover" by "For positive singular values, as in the paper, these cover".
- Quoted: "when no nonzero erased matrix has zero normal part". Replace by "when no nonzero matrix $H$ supported on the erased entries has $BH=0$".
- The imported library already contains the uniqueness criterion (`nucNorm_unique`; ours is a short corollary) and the algebra of the correction (`normalProj_tiltRepair`, `tiltRepair_cancel`). Add:
> The imported library of Kline already contains the uniqueness criterion (`nucNorm_unique`), from which `unique_of_certNorm_lt_one` follows, and the cancellation step of the correction for general interpolating matrices (`tiltRepair_cancel`).
- "uses neither" → "uses neither repository".

**6. README, paragraph after the table.**
- Quoted: "how formula (15) gives Proposition 6". The cell also needs the gap probability. Replace by "how formula (15) and the gap (8) give Proposition 6".
- Quoted: "including the proof of (15)". This is understated, since `bit_average_second` and `second_moment_solution` are parts of that proof. Replace by "including the error estimates behind (15)".

**7. README, first paragraph: unclear without Lean.**
Quoted: "The CI build compiles every Lean file in it, contains no `sorry`, and its axiom report shows only…"
Replacement:
> The CI build compiles every Lean file in it. The files contain no `sorry` (Lean's marker for a missing proof), and the axiom report for the 67 listed declarations shows only Lean's three standard axioms, `propext`, `Classical.choice` and `Quot.sound`.

**8. lean/README.**
- "pinned in `lake-manifest.json`" → "pinned in `lean-toolchain` and `lake-manifest.json`". The manifest does not fix the Lean version.
- "which supplies the nuclear norm and its lower bound" is understated and unclear. Replace by "which supplies the nuclear norm, its growth bound in the feasible directions and the uniqueness criterion" (`tiltObj_growth`, `nucNorm_unique`).
- "the scalar functions (9)–(11)" → "the scalar functions (9), the identities (10) and the contraction (11)".
- "the real matrices of Section 5 and the complex ones of Section 3 agree" → "the gap condition and the interpolation map in the real form of Section 5 agree with their complex forms in Section 3".

**9. Docstrings.**
- `BitAverage`: "are the exact identities behind (15)" claims completeness. The paper's $ADF^*=DF^*+zHY$, for example, is not there. Replace by "are exact identities used for (15) and for the row equation (16)".
- `unique_of_certNorm_lt_one`: "The deterministic step of the recovery statement" → "The last step of the recovery statement of Theorem 1, which is deterministic". The correction step is deterministic too.
- `Scalars` header: "`u(z)` is the branch at zero" → "in the paper `u(z)` is the branch at zero". The same file says this is not stated in Lean.
- `prop6_of_approx`: "any functions that are bounded by `K` on the circle" omits hypothesis `hℓ`. Add "with `ℓ ≠ 0`".

### Sentences and cells checked

| Text | Items | Outcome |
|---|---|---|
| README table | Rows: all eight numbered results present | SUPPORTED |
| README table, column 2 | All rows. Lemma 3's own proof invokes no cited theorem, so "using the cited results" is harmlessly cautious there | SUPPORTED |
| README table, column 3 | Theorems 1 and 2; Lemmas 3 and 4 and Proposition 5 ("no"); Proposition 8 | SUPPORTED |
| README table, column 3 | Proposition 6 | SUPPORTED, once item 1 names the branch identification |
| README table, column 3 | Lemma 7 | SUPPORTED; pointer incomplete (item 4) |
| README opening | Library, files compiled, no `sorry`, axioms | SUPPORTED; unclear (item 7) |
| README paragraph | Deterministic parts / "The rest…" | slightly OVERSTATED / UNDERSTATED (item 6) |
| README paragraph | Budget; AI reviews (agrees with the paper's "Role of AI") | consistent with the paper; budget not checkable |
| Bullet, Theorems 1 and 2 | `minimizer_iff_certNorm_le_one`; the C < c and unique-minimizer sentences (strictness, gap on the initial erasures, erased subsets) | SUPPORTED |
| Bullet, Theorems 1 and 2 | "start from…"; 2×2 example; "Not formalized" | MISDESCRIBED (mild); unclear; incomplete (items 2, 3) |
| Bullet, Proposition 6 | Form of the bound, C independent of n, `bit_average_second`, `second_moment_solution` | SUPPORTED |
| Bullet, Proposition 6 | Hypotheses, "both proved in the paper", (9) | OVERSTATED (mild; item 1) |
| Bullet, Lemma 7 and Proposition 8 | (12), 1/g bound, factor n, "Not formalized" | SUPPORTED (wording: item 4) |
| Bullet, Appendix A | Orthonormal frames, μ = 1, no recovery statement | SUPPORTED |
| Bullet, Earlier | Three DeepMind theorems; Hariri's recovery theorem with probability, minimax bound, rate above one | SUPPORTED |
| Bullet, Earlier | "These cover…" | OVERSTATED for zero singular values (item 5) |
| lean/README | Certificate group, Resolvent/BitAverage, Proposition 6 group, Walsh, audit file, `build.sh` (fails on warnings, 512 KiB log cap), `compare_statements.py` not in CI, workflow path | SUPPORTED |
| lean/README | Pinning, Basic, Scalars, Bridge lines | item 8 |
| Changed docstrings | `Basic`; `bit_average_first`, `bit_average_second` (both formulas recomputed); `ErasureGap`; `Converse` header and comments; gap 256/625; `recovery_exFrame`; `a_col`; `recovery_of_pilot`; `PropSix` (n, n′, finite ε); `forced_bit_second_moment`; `scalar_identities`; `contraction_at_one`; `uniform_branch`; `Weighted` header; `coefficient_bound_of_circle₁`; `prop6C₂` | SUPPORTED |
| Changed docstrings | Four phrases | item 9 |

### Not checked

- I ran no Lean. The CI result is taken as given. I read statements and only some proofs.
- The two external repositories online: links, dates, authorship, and files beyond the copies supplied. Whether they are "earlier" is therefore unchecked.
- The correctness of the paper's proofs, and whether main.tex agrees with the PDF text (I used the PDF text for numbering).
- Historical claims: the use of `compare_statements.py` during parallel work, and the budget.

## Round 2

Round 2 verdict: CLEAN WITH MINOR ITEMS

All nine round 1 items are resolved. There is one new SHOULD-FIX, and it comes from my own round 1 wording.

### Round 1 items

| Item | Status | What is there now |
|---|---|---|
| 1. Proposition 6 hypotheses and branch | resolved | The conditions on P, Q, d and R are stated. The gap probability is credited to Blanchi's theorem. The smallest-modulus root is listed as not identified with the branch at zero. One refinement is below. |
| 2. "Normal matrix", `thinned_certificate`, example | resolved | It now says BZ₀ = Z₀. The norm bound appears only where it is used. `unique_of_certNorm_lt_one` is explained before `recovery_exFrame`, and the example is correctly attached to it. |
| 3. "Not formalized" list, Theorems 1 and 2 | resolved | The inverse of (2), the lower bounds on C and the size of Δ are named. |
| 4. (10) in the Lemma 7 bullet | resolved | (10) is named with its two declarations. The invertibility condition is stated and L is identified. |
| 5. Earlier formalizations | resolved | Positive singular values, the BH = 0 condition, the imported library and "neither repository" are all in place. |
| 6. Paragraph after the table | resolved | Both phrases are corrected. |
| 7. Opening paragraph | resolved | `sorry` and the axioms are explained, and the count of 67 is right. |
| 8. Layout file | resolved | All four lines are corrected. |
| 9. Docstrings | resolved | All four are corrected, and the header of `Certificate.lean` was changed to match. |

### New or changed sentences

**SHOULD-FIX, README, Proposition 6 bullet.** This is a missing uniformity condition.

Quoted: "takes projections $P,Q$ whose diagonal entries are close to $\sqrt q$, with $p<q<1$, weights $d\ge0$, …" together with "with $C$ independent of $n$".

In `prop6_assuming_second_moment`, the constant C (and R₀ and κ₀) is chosen after p, q₀, q₁ and g. It is uniform only for q in the fixed interval [q₀, q₁] with p < q₀ and q₁ < 1. Since q = (1 − k/n)² changes with n, "p < q < 1" alone does not give a C independent of n. The paper's setting supplies the interval, because q → (1 − a)² > p.

Replace "with $p<q<1$" by:
> with $q$ in a fixed closed interval inside $(p,1)$

Replace "The first two bounds of (1) give the condition on $P,Q$ for all large $n$." by:
> The first two bounds of (1), with $k/n\to a$ and $p<(1-a)^2$, give the conditions on $P,Q$ and $q$ for all large $n$.

**No other findings.**
- **Theorems 1 and 2:** the strict and weak inequalities, the gap on the initial erasures and the erased subsets match `certNorm_lt_of_pilot` and `recovery_of_pilot`. The gap on the erased set matches `unique_of_certNorm_lt_one`.
- **Earlier formalizations:** `nucNorm_unique` and `tiltRepair_cancel` exist in version 1.1.0 of the library and do what the sentence says. The second applies here with A = −Z₀.
- **Layout file:** `tiltObj_growth` and `nucNorm_unique` support the new description of the library.
- **Lean comments:** all changed lines are accurate. The added "with `ℓ ≠ 0`" matches hypothesis `hℓ` of `prop6_of_approx`.

### Checked and not checked

The supplied comment diff is identical to the difference between the two commits, which touches only comments in four files. I ran no Lean, took the CI result as given, and did not reread unchanged sentences or the external repositories.

## Round 3

Round 3 verdict: CLEAN WITH MINOR ITEMS

No MUST-FIX. Fix items 1 and 2 before the paper is frozen.

**1. SHOULD-FIX, paper.** Quoted: "It proves the algebra and the norm step by which Section 5 corrects an approximate certificate."
This can be read as proving that Δ is small, the main analytic step. Lean assumes that bound (`certNorm_lt_of_pilot`). Replace by:
> It proves the algebra by which Section 5 corrects an approximate certificate, and that the corrected certificate has norm below c when the correction is small enough. That the correction is this small is not formalized.

**2. SHOULD-FIX, paper.** Quoted: "It also proves the formulas (9)–(12) and…"
(9) defines u as the branch at zero; Lean uses the root of smallest modulus. The README says so; the paper does not. Replace by:
> It also proves the formulas (10)–(12), with u the root of (9) of smallest modulus, and the strong incoherence of the matrices in Appendix A. That this root is the branch at zero is not formalized.

**3. SHOULD-FIX, audit/README.** Quoted: "compared every audited Lean statement… all 64 statements".
This conflicts with the 67 declarations in VERIFICATION.md. The list had 65 entries before that review's changes and gained two afterwards. I infer that the 65th is `setup_check`; please confirm. Replace the first two sentences by:
> On 25 December 2026 a process-separated AI reviewer compared the 64 mathematical statements then in the audit list [with the paper](lean-fidelity.md). It found all of them true as stated and asked for ten small changes, which were made. The list now has 67 entries: these, a set-up check, and two statements about a 2×2 example added afterwards.

**4. SHOULD-FIX, audit/README.** Quoted: "checked every sentence that describes the formalization".
I checked only the changed Lean comments, not all of them. Replace by:
> A second reviewer checked [the README section, `lean/README.md`, the paper's section, the related release records and the changed Lean comments](lean-prose-check.md) against the Lean source.

**Supported**
- **Abstract:** it claims no more than the table and notes (`unique_of_certNorm_lt_one`).
- **Paper:** "exactly when", the C < 1 sentence, Proposition 6 with both assumptions, Appendix A, and the closing list, which does not claim to be complete.
- **Records:** the VERIFICATION, ADMISSION and search-log sentences about Lean, and the `compare_statements.py` line. The "no earlier Lean proof" sentence agrees with the external files I was given.

**Contradictions:** only 64 against 67 (item 3).

**Not checked:** `make lean`, the CI pages, the searches and the external repositories online.
