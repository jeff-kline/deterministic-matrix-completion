# The sharp threshold for nuclear-norm completion of strongly incoherent matrices

Jeffery Kline

**Status: version 1.0.0 admitted 2026-12-25.** Tag [`v1.0.0`](https://github.com/jeff-kline/deterministic-matrix-completion/releases/tag/v1.0.0), version DOI [10.5281/zenodo.25633180](https://doi.org/10.5281/zenodo.25633180), all versions [10.5281/zenodo.25633179](https://doi.org/10.5281/zenodo.25633179). The archive has been verified. The proofs passed process-separated AI reviews; admission is a release decision, not peer review, and independent expert review is pending. [Read the paper (PDF)](paper/main.pdf) · [Check the proof and computations](VERIFICATION.md) · [Release record](ADMISSION.md)

Nuclear-norm minimization is a standard convex method for filling in the missing entries of a low-rank matrix. [Candès and Tao](https://arxiv.org/abs/0903.1476) proved in 2009 that it recovers a matrix with a small strong incoherence parameter from a random sample of entries whose size is within logarithmic factors of the minimum. When the rank is proportional to the dimension, we find the exact limiting fraction of entries that this method needs for such matrices. It equals the threshold that [Amelunxen, Lotz, McCoy and Tropp](https://arxiv.org/abs/1303.6672) found for Gaussian measurements.

Let $X$ be a fixed real $n\times n$ matrix of rank $k$, with $k/n\to a\in(0,1)$, that satisfies [Candès and Tao](https://arxiv.org/abs/0903.1476)'s conditions with parameter $n^{o(1)}$. Roughly, its row and column spaces are spread evenly over the coordinates and are not aligned with each other at any single entry. Observe a uniformly random fraction $b$ of its entries. With probability tending to one, $X$ is the unique minimizer if $b$ is above the Gaussian threshold $b_1(a)$, and $X$ is not a minimizer if $b$ is below it. At half rank the threshold is about 90.5\% of the entries.

[Kline](https://doi.org/10.5281/zenodo.25587756) recently proved this for matrices whose sets of left and right singular vectors are independent and uniformly random. Here the matrix is fixed and only the sample is random. The main new step is a weighted estimate for the inverse of a random linear system. It lets us turn an approximate certificate of optimality into an exact one, although the certificate and the system depend on the same sample. The proof also uses a recent spectral-edge theorem of [Blanchi](https://hexagonmath.org/abs/2612.06537v1). We also find the limit of the least operator norm of the normal part in the dual certificate equations, which crosses one at the recovery threshold. Several deterministic steps of the proof, including the criterion for unique recovery, are formalized in Lean 4.

## What is new

Amelunxen, Lotz, McCoy and Tropp located the threshold for Gaussian measurements. Donoho, Gavish and Montanari wrote in 2013 that entrywise measurements lead to "a phase transition at a different location" ([p. 12](https://arxiv.org/abs/1302.2331v1)), citing simulations of Tanner and Wei at $n=80$. In December 2026, [Kline, Theorems 1 and 2](https://doi.org/10.5281/zenodo.25587756) proved that the limiting threshold for random entries is the Gaussian one when the left and right singular frames are independent and uniformly random. The present paper fixes both singular spaces and the way they are paired. Only the sampled entries are random. The result concerns the limit and does not bound the distance from it at a given $n$.

- **Recovery (Theorem 1, principal result).** For each fixed sequence satisfying the conditions below, observing a fraction $b>b_1(a)$ gives unique recovery with probability tending to one. For $b<b_1(a)$, with probability tending to one another completion has strictly smaller nuclear norm.
- **Certificate norm (Theorem 2).** Under the same assumptions, the least operator norm of a normal correction converges in probability to the unique $c>0$ with $b_c(a)=b$ when $a(2-a)<b<1$. It tends to infinity in probability for $b\le a(2-a)$.

The new proof replaces averaging over the singular frames with estimates for paths of matrix entries. Propositions 6 and 8 control the correction when the approximate certificate and the inverse use the same erasures. The threshold formula, the certificate curve and the idea of retaining a random subset of erasures come from earlier work.

These comparisons are limited to the [sources searched](audit/P1-SEARCH-LOG.md).

## Which matrices and samples qualify?

Write $X=U\Sigma V^\top$, with orthonormal columns in $U,V$ and arbitrary positive diagonal entries in $\Sigma$. Put $a_n=k/n$. The largest absolute entry of each of the following three matrices must be at most $n^{-1/2+o(1)}$.

```math
UU^\top-a_n I,\qquad VV^\top-a_n I,\qquad UV^\top.
```

The first two matrices measure how the singular spaces meet coordinate directions. The third measures how the spaces are paired. Section 1 gives examples with identical left and right spaces. It also gives projections of rank $3n/4$ that satisfy the first two bounds yet fail recovery with probability tending to one even at 99% observation. This example shows the risk of dropping the third bound. The precise exponent needed there remains open.

Choose a uniform subset of $m$ entries with $m/n^2\to b\in(0,1)$, or observe each entry independently with probability $b$. Minimize the sum of singular values among matrices matching those entries. The estimator receives only the observed values and their locations. Theorem 1 leaves equality open. The probability statement concerns each sequence fixed in advance. It does not guarantee one sample that works for all targets.

## The two thresholds

Let $T$ have density $\sqrt{4-x^2}/\pi$ on $[0,2]$. Equation (2) defines

```math
b_c(a)=a(2-a)+\min_{t\ge 0}
\left\{\frac{a(1-a)t^2}{c^2}+(1-a)^2\mathbb E[(T-t)_+^2]\right\}.
```

A normal correction is a matrix $Z$ with $U^\top Z=0$ and $ZV=0$ such that $UV^\top+Z$ vanishes on the missing entries. Its least operator norm is taken as infinity if no correction exists. Theorem 2 gives the limit for every observation fraction in $(0,1)$. Crossing norm one gives the recovery transition.

At half rank the dimension count is 75% and the recovery threshold is about 90.54%. Between these values the limiting correction norm is finite and exceeds one, so nuclear-norm minimization fails. These are asymptotic predictions for this objective. The paper makes no claim of an optimal threshold over all recovery methods.

## Earlier work

[Candès and Recht](https://doi.org/10.1007/s10208-009-9045-5) gave exact-recovery guarantees for matrix completion by nuclear-norm minimization, and [Candès and Tao](https://arxiv.org/abs/0903.1476) introduced strong incoherence. [Chen](https://doi.org/10.1109/TIT.2015.2415195), [Hariri](https://arxiv.org/abs/2611.40571v2) and [Yan et al.](https://arxiv.org/abs/2612.05894v1) give guarantees with weaker incoherence hypotheses. At proportional rank their cited sample bounds exceed the number of entries or require full observation.

[Amelunxen et al.](https://arxiv.org/abs/1303.6672) give the Gaussian benchmark. [Oymak and Tropp](https://arxiv.org/abs/1511.09433) extend it to measurement matrices with independent, symmetric, standardized entries of bounded moments. [Dudeja, Sen and Lu](https://arxiv.org/abs/2208.02753) proved universality for linear regression with a separable convex penalty under spectral and entrywise conditions on a nearly deterministic matrix whose columns have random signs. A sample of single matrix entries is a measurement of neither kind. In simulations of [Tanner and Wei](https://doi.org/10.1137/120876459) at $n=80$, nuclear-norm minimization recovered lower ranks from random entries than from Gaussian measurements. We have not run simulations. This proof uses the approximation and comparison results of [Kline, version 1.1.0](https://doi.org/10.5281/zenodo.25587756), the spectral edge theorem of [Blanchi](https://hexagonmath.org/abs/2612.06537v1) and the matrix concentration estimates of [Bandeira, Boedihardjo and van Handel](https://arxiv.org/abs/2108.06312v2). Of Kline's results, the extension here covers Theorems 1 and 2. The results on other invariant norms and on a modified objective are outside its scope.

## Paper and verification

| Claim | Evidence and scope |
|---|---|
| Theorems 1 and 2 | Paper proof using the cited results. The upper bound uses Blanchi's spectral edge theorem. |
| Weighted inverse and correction | Sections 3–5. Proposition 8 requires the specific marked paths of Proposition 5. Arbitrary polynomials of the observation mask are excluded. |
| Explicit half-rank family | Appendix A proves the construction. Integer checks cover orders 32, 512 and 8192. |
| Finite calculations | Algebra checks and a numerical evaluation of the half-rank threshold. The asymptotic estimates require the proof. |

[LaTeX source](paper/main.tex) · [Reproduction instructions](VERIFICATION.md) · [Review findings](audit/README.md) · [Second proof review](audit/PROOF-REVIEW-2.md) · [Corrections](CORRECTIONS.md)

AI assisted the derivations, the computer verification, the literature search and the exposition under the author's direction. Process-separated AI reviews checked the proofs and certificates; they are not independent expert peer review, and no independent human expert has examined the proofs. The release repository records the sources, the reviews and their dispositions.

## Lean formalization

The formalization is in [`lean/`](lean/) (Lean 4 with Mathlib and the Lean library of [Kline, version 1.1.0](https://doi.org/10.5281/zenodo.25587756)). The CI build compiles every Lean file in it. The files contain no `sorry` (Lean's marker for a missing proof), and the axiom report for the 67 listed declarations shows only Lean's three standard axioms, `propext`, `Classical.choice` and `Quot.sound`.

| Result | Proof in the paper | Formalized in Lean 4 |
|---|---|---|
| Theorem 1 (recovery) | yes, using the cited results | partial: recovery from a corrected approximate certificate, and $X$ is a minimizer exactly when $C\le1$ (see below) |
| Theorem 2 (certificate norm) | yes, using the cited results | partial: the correction of an approximate certificate and the resulting bound on $C$ (see below) |
| Lemmas 3 and 4, Proposition 5 | yes, using the cited results | no |
| Proposition 6 (weighted inverse estimate) | yes, using Blanchi's theorem for the gap (8) | yes, assuming the second formula of (15) and that the gap (8) fails with probability $O_K(n^{-K})$ (see below) |
| Lemma 7 (entry control) | yes, using Blanchi's theorem for the gap (8) | partial: the formulas (10) and (12) that its proof uses (see below) |
| Proposition 8 (weights from the same erasures) | yes, using the cited results | partial: the formula (12), the bound for the interpolation map on the gap event and the norm bound for partial traces (see below) |

Lean checks several deterministic parts of the proof: when a certificate gives recovery, how an approximate certificate is corrected, and how formula (15) and the gap (8) give Proposition 6. The rest is mostly probability and asymptotic analysis, including the error estimates behind (15) and every statement that holds with probability tending to one. Formalizing it was outside the budget for this release.

Process-separated AI reviews have checked the paper's proofs; no independent human expert has examined them.

- **Theorems 1 and 2.** Let $X=U\Sigma V^\top$ have orthonormal frames and positive singular values, and let any set of entries be erased. `minimizer_iff_certNorm_le_one` proves that $X$ is a minimizer exactly when $C\le1$. `unique_of_certNorm_lt_one` proves that $X$ is the unique minimizer when $C<1$ and there is a gap on the erased set; `recovery_exFrame` applies it to a $2\times2$ example with one erased entry. `thinned_certificate`, `certNorm_lt_of_pilot` and `recovery_of_pilot` start from a matrix $Z_0$ with $BZ_0=Z_0$ and a gap on the initial erasures. With the correction $\Delta$ of Section 5, $Z_0+\Delta$ satisfies the certificate equations exactly on the retained erasures. If $\lVert Z_0\rVert\le c'$ and $\lVert\Delta\rVert<c-c'$, then $C<c$ there. If $\lVert Z_0\rVert\le c'$ and $\lVert\Delta\rVert<1-c'$, then $X$ is the unique minimizer for every erased set inside the retained erasures. Not formalized: that a suitable $Z_0$ exists and $\Delta$ is this small with probability tending to one, the probability of the gap, the curve (2) and its inverse, the limit (4) and the lower bounds on $C$ that follow from it, and the coupling of the erasures with the requested sample.
- **Proposition 6.** `prop6_assuming_second_moment` takes projections $P,Q$ whose diagonal entries are close to $\sqrt q$, with $q$ in a fixed closed interval inside $(p,1)$, weights $d\ge0$, and a circle $\lvert z\rvert=R$ with $R>1$ close to one. It assumes that the second formula of (15) holds on this circle with error at most $\varepsilon$ in operator norm. It bounds the norms of both partial traces of $\mathbb E[T_jDT_j^\top]$ by $CR^{-2j}(L(d)+n\varepsilon)$ plus $n\lVert d\rVert_\infty$ times the probability that the gap (8) fails, with $C$ independent of $n$. The first two bounds of (1), with $k/n\to a$ and $p<(1-a)^2$, give the conditions on $P,Q$ and $q$ for all large $n$. With the error $O(n^{-1-\delta})$ in (15), proved in the paper, and the probability $O_K(n^{-K})$ in (8), which the paper derives from Blanchi's theorem, this is (7). Lean also proves the formulas (9)–(11) (`scalar_identities`, `scalar_resolvent`, `uniform_branch`), the exact row identity behind (16) (`bit_average_second`) and the last algebraic step to (15) (`second_moment_solution`). Not formalized: the error estimates in the proof of (15), the probability of the gap, and that the root $u(z)$ of smallest modulus used in Lean is the branch at zero of (9).
- **Lemma 7 and Proposition 8.** The formulas (10) are proved by `scalar_identities` and `scalar_resolvent`. `forced_bit` proves the one-bit inverse formula (12), which both proofs use, whenever both inverses exist. `interpMap_norm` proves $\lVert L\rVert^2\le1/g$ on the gap event for the interpolation map $L$ of Section 5, and `pTr_norm_le` bounds the partial traces by $n$ times the operator norm. Not formalized: the entry estimate of Lemma 7, its moment argument with (13) and (14), and the expectation and concentration arguments (17)–(19) for Proposition 8.
- **Appendix A.** For the explicit half-rank matrices, `explicit_strongly_incoherent` and `explicit_strong_incoherence_mu_one` prove that the frames are orthonormal and satisfy the conditions of Candès and Tao with $\mu=1$. Lean proves no recovery statement for them.
- **Earlier formalizations.** Google DeepMind's public repository [`formal-papers`](https://github.com/google-deepmind/formal-papers) already formalizes the subdifferential of the nuclear norm (`mem_nuclearNormSubdiff_iff_exists_witness`), that a dual certificate makes $X$ a minimizer (`isNuclearCompletionMinimizer_of_dualCert`), and that a strict one makes it the unique minimizer when no nonzero matrix $H$ supported on the erased entries has $BH=0$ (`nuclearNorm_lt_of_strictDualCert`). For positive singular values, as in the paper, these cover `subgradient_structure`, the step from a certificate to a minimizer in `minimizer_iff_certNorm_le_one`, and `unique_of_certNorm_lt_one` here. The imported library of Kline already contains the uniqueness criterion (`nucNorm_unique`), from which `unique_of_certNorm_lt_one` follows, and the cancellation step of the correction for general interpolating matrices (`tiltRepair_cancel`). [Hariri's repository](https://github.com/ehariri/optimal-matrix-completion) proves in Lean a recovery theorem for random entries, with its probability statement, and a minimax lower bound. At proportional rank the sampling rate its recovery theorem requires exceeds one for large $n$. The formalization here uses neither repository.

## Citation

Jeffery Kline, *The sharp threshold for nuclear-norm completion of strongly incoherent matrices*, version 1.0.0, 2026, [doi:10.5281/zenodo.25633180](https://doi.org/10.5281/zenodo.25633180). All versions: [doi:10.5281/zenodo.25633179](https://doi.org/10.5281/zenodo.25633179). See the [citation metadata](CITATION.cff) and [correction policy](CORRECTIONS.md).

The paper is also deposited on Hexagon as [hexagon:2612.07928](https://hexagonmath.org/abs/2612.07928) under CC BY 4.0. Hexagon does not assign DOIs, so please cite the version DOI.

## License

The original paper, source, documentation and code are distributed under the [GNU General Public License, version 3 only](LICENSE). The paper itself (the `.tex` files and `main.pdf` in `paper/`) is also available under CC BY 4.0.
