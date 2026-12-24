# The Gaussian phase transition for strongly incoherent matrix completion

Jeffery Kline

**Status: v1.0.0 release candidate.** Independent expert review is pending. [Read the paper (PDF)](paper/main.pdf) · [Check the proof and computations](VERIFICATION.md) · [Release record](ADMISSION.md)

We prove that nuclear-norm minimization has the same limiting recovery threshold for uniformly sampled entries of a fixed strongly incoherent matrix as for Gaussian measurements. Let $X$ be a real $n\times n$ matrix with rank $k$, where $k/n\to a\in(0,1)$. Assume the strong incoherence conditions of Candès and Tao with parameter $n^{o(1)}$. The singular spaces, their relative orientation and all positive singular values are fixed before sampling.

Above the Gaussian threshold, $X$ is the unique minimizer with probability tending to one. Below it, $X$ fails to minimize the nuclear norm with probability tending to one. At half rank the threshold is about 90.5\% of the entries. We also determine the limiting minimum operator norm of the normal component in the dual certificate equations.

Both limits were known for independent uniformly random singular frames. For fixed frames, the main difficulty is to correct an approximate certificate without losing control of its operator norm. We prove a weighted inverse estimate that allows the correction and the approximate certificate to depend on the same sample.

## What is new

Amelunxen, Lotz, McCoy and Tropp identified the Gaussian threshold. For random entries, [Kline, Theorems 1 and 2](https://doi.org/10.5281/zenodo.25587756) obtained the recovery threshold and the certificate limit for independent uniformly random singular frames. The present paper fixes both singular spaces and the way they are paired. Only the sampled entries are random.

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

[Candès and Tao](https://arxiv.org/abs/0903.1476) introduced strong incoherence. [Chen](https://doi.org/10.1109/TIT.2015.2415195), [Hariri](https://arxiv.org/abs/2611.40571v2) and [Yan et al.](https://arxiv.org/abs/2612.05894v1) give guarantees with weaker incoherence hypotheses. At proportional rank their cited sample bounds exceed the number of entries or require full observation.

[Amelunxen et al.](https://arxiv.org/abs/1303.6672) give the Gaussian benchmark. This proof uses the approximation and comparison results of [Kline, version 1.1.0](https://doi.org/10.5281/zenodo.25587756), the spectral edge theorem of [Blanchi](https://hexagonmath.org/abs/2612.06537v1) and the matrix concentration estimates of [Bandeira, Boedihardjo and van Handel](https://arxiv.org/abs/2108.06312v2). Of Kline's results, the extension here covers Theorems 1 and 2. The results on other invariant norms and on a modified objective are outside its scope.

## Paper and verification

| Claim | Evidence and scope |
|---|---|
| Theorems 1 and 2 | Paper proof using the cited results. The upper bound uses Blanchi's spectral edge theorem. |
| Weighted inverse and correction | Sections 3–5. Proposition 8 requires the specific marked paths of Proposition 5. Arbitrary polynomials of the observation mask are excluded. |
| Explicit half-rank family | Appendix A proves the construction. Integer checks cover orders 32, 512 and 8192. |
| Finite calculations | Algebra checks and a numerical evaluation of the half-rank threshold. The asymptotic estimates require the proof. |

[LaTeX source](paper/main.tex) · [Reproduction instructions](VERIFICATION.md) · [Review findings](audit/README.md) · [Corrections](CORRECTIONS.md)

AI assisted the derivations, the computer verification, the literature search and the exposition under the author's direction. Process-separated AI reviews checked the proofs and certificates; they are not independent expert peer review, and no independent human expert has examined the proofs. The release repository records the sources, the reviews and their dispositions.

## Citation

Jeffery Kline, *The Gaussian phase transition for strongly incoherent matrix completion*, v1.0.0 release candidate, 2026. Identify the Git commit used until a permanent archive is available. [Citation metadata](CITATION.cff)

## License

The original paper, source, documentation and code are distributed under the [GNU General Public License, version 3 only](LICENSE).
