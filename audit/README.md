# Proof review and issue record

24 December 2026. The [paper](../paper/main.pdf) gives the proof. This record explains what the reviews tested and how the statements changed. All examinations were AI-assisted. No independent human expert has reviewed the argument.

## What was examined

Two fresh AI contexts first received the theorem statements and definitions without the proofs. Both submitted initial objections and possible tests before receiving the draft. One then examined the entire proof, the other concentrated on Sections 3 and 4. They worked separately through their first reports. These two used the same model family and may share errors. The subsequent comparison of findings and the check of the revision were informed reviews.

The full examination traced both main conclusions from their hypotheses. The focused examination checked the rank-one formulas, analytic estimates for the inverse, weighted partial traces and the transfer to weights derived from the same mask. Both examined the relevant source statements. They accepted the external theorems as inputs. The focused examination identified a material restriction on Proposition 8.

## Issues and dispositions

| Type | Finding | Disposition in this version |
|---|---|---|
| Missing hypothesis | Bounds on the size and bit changes of an arbitrary polynomial pilot do not imply the finite-sum estimate in Section 4. | Propositions 5 and 8 specify the marked-path construction. Section 5 uses exactly that pilot. The restrictions on the target and samples are unchanged. |
| Documentation | The scalar formulas in Section 3 divide by the erasure probability. | Section 3 specifies a strictly positive fixed probability below the limiting normal dimension fraction. Section 5 chooses it in this interval. |
| Documentation | A comparison restricted to classical results would miss recent fixed-target bounds and the earlier alignment example. | Section 1 compares Hariri and Yan et al. at proportional rank and credits Kline's earlier obstruction. The bibliography specifies the sources for numbering. |

**Why the hypothesis matters.** In the finite sum, a product with its transpose must average to a scalar on the relevant normal space, up to vanishing operator error. Lemma 3 gives this conclusion for marked paths. An unrestricted polynomial could include deterministic arrays that single out coordinates. A counterexample test using Walsh blocks exposed this distinction. The paper makes no assertion for the larger class.

**Revision check.** Projection, the odd polynomial in the singular values and marking the endpoints preserve the finite path representation. The first part of Section 4 holds the truncation length fixed and obtains a coefficient independent of that length and of the chosen pilot. The tail estimate can depend on the pilot. It is sent to zero for each fixed pilot before the error tolerance decreases. The focused reader rechecked that order of limits and the use of the revised propositions. The assembled document was compared to the corrected sources. The changes made after that comparison and before `d31e37a` concern the opening, date, text extraction, PDF bookmarks and AI disclosure. Later changes to the title, abstract, introduction, open questions and the statement of Proposition 6 are described in the second review.

## Second review

A later [line-by-line review](PROOF-REVIEW-2.md) by an AI system from a different model family rederived the steps of Sections 2–5 and the appendix. It found no gap or error in the proofs, given the cited external results. It led to added credit for earlier work on entry sampling and to a self-contained statement of Proposition 6. The table there gives the extent of each check.

## Lean reviews

On 25 December 2026 a process-separated AI reviewer compared the 64 mathematical statements then in the audit list [with the paper](lean-fidelity.md). It found all of them true as stated and asked for ten small changes, which were made. The list now has 67 entries: these, a set-up check, and two statements about a $2\times2$ example added afterwards. A second reviewer checked [the README section, `lean/README.md`, the paper's section, the related release records and the changed Lean comments](lean-prose-check.md) against the Lean source. Neither found a must-fix item. The reviews did not examine the proof scripts, which Lean checks.

## A route through the proof

1. For the lower bound, compare the finite computations in Section 2 to [Kline, Sections 2–3](https://doi.org/10.5281/zenodo.25587756). A strictly positive limiting residual rules out a correction in the operator ball. For the upper bound, a vanishing normalized residual alone gives no exact certificate.
2. In Section 3, [Blanchi, Theorem 1.1](https://hexagonmath.org/abs/2612.06537v1) supplies the spectral edge. The block replication argument upgrades the probability bound. Check how the line sum in Proposition 6 enters before taking absolute values. In (12) the analytic rank-one formula uses transpose. The second moment uses the adjoint.
3. In Section 4, compare (17) for finite sums with the tail estimate derived from (18). The independence used for the auxiliary signs does not separate the residual from the erasures. Check the matrix variance bound (19) for both partial traces.
4. In Section 5, condition on the initial erasure mask. Only the independent retention indicators are fresh. The bound of [Bandeira, Boedihardjo and van Handel](https://arxiv.org/abs/2108.06312v2) controls operator norm. The final failure event depends on the retained mask and the target, so its law is unchanged as the approximation tolerance decreases. The strict subgradient inequalities give the two different outcomes in Theorem 1.

## Evidence and limits

The [reproducible checks](../VERIFICATION.md) cover finite algebra, example matrices and the numerical illustration. The [prior-work record](P1-SEARCH-LOG.md) gives the search scope. For the version at `d31e37a`, a separate AI reader compared the assembled abstract, README, theorems, examples and attribution with the cited predecessor. For that version, a visual check covered all 16 pages, and GitHub's Markdown renderer preserved the 30 inline and two display expressions. These checks cannot certify the asymptotic proof. In particular, the transfer of the finite path calculations and the uniform estimates for the inverse deserve further expert scrutiny.
