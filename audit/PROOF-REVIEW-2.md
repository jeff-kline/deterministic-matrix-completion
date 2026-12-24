# Second proof review

24 December 2026. Object: the proofs at commit `d31e37a`, in `paper/paths.tex`, `paper/inverse.tex`, `paper/weights.tex` and `paper/closing.tex`. Reviewer: an AI system (Claude Opus 5.6) from a different model family than the two contexts in the [first record](README.md). It is not an independent expert review.

**Conclusion.** No gap or error was found in the proofs of Theorems 1 and 2, given the cited external results listed below. Three documentation findings are recorded at the end.

**What was known beforehand.** The review was informed, not blind. The reviewer had read the first record, including its finding on Proposition 8, before starting. It read the two earlier proof reports in full only after completing its own derivations.

## What was rederived

| Item | What was checked | Result |
|---|---|---|
| Lemma 3 | The three reductions on an exact partition, with the mark weight frozen first. The terminal counts $d\ge 2v$ for closed cycles, $2v-1$ for a rooted cycle, $d+1\ge 2v$ for an open path and $2(v-2)+2$ for a fixed entry. The persistence of two shared classes in the variance. The moment bound (3) by induction on sites. | Holds |
| Transfer to (4) | Each approximation error in the predecessor's Sections 2–3 is a finite trace test on simple paths, so Lemma 3 applies to it. The clipping step uses only moments and maps that are Lipschitz in normalized Frobenius norm. | Holds, using the predecessor's Lemmas 3.5–3.6 |
| Lemma 4 | Constant survival probability of a simple path under coloring. Distinct marks use disjoint mask blocks. The two parameters in (5) are at most the operator norm and the largest entry of the input. The toggle bound from multilinearity. | Holds |
| Proposition 5 | The error budget $3\eta/4$, the strict norm bound $c'$, and the factor $\sqrt n$ in the second-order toggle term. | Holds |
| Gap (8) | Block replication gives failure probability $o(n^{-D})$ for each fixed $D$. The centered entries of $P\otimes Q$ are at most $N^{-1/4+o(1)}$ with $N=n^2$, inside the logarithmic hypothesis of Blanchi's Theorem 1.1. | Holds |
| (9)–(11) | All identities by substitution. At $z=1$ the roots are $p/[q(1-p)]$ and $1/\rho$, and the margin in (11) is $p(q-p)/[q(1-p)]$. | Holds |
| (12) and Lemma 7 | The Schur complement formula. The closing inequality for the two moment quantities. The probability count at $m=256$. The three-circles step. | Holds |
| (15)–(16) and Proposition 6 | The row identity with $p(1-\lambda)\ell=(1-p)\lambda$. The conjugations, the coefficient $(1-p)/(p^2\lvert\ell\rvert^2)$, and the variance bound with Cauchy–Schwarz that keeps the error at $n^{-1-\delta}$ in operator norm. The signed identity coefficient is evaluated on a maximizing line before absolute values. | Holds |
| Proposition 8 | The bound (17) has no dependence on the truncation length. The exponent $(j+1)/m$ in (18). The order of limits. Both parts of (19), and the fourth-moment step that follows it. | Holds for the marked-path pilots named in the statement |
| Section 5 | Exact cancellation on retained erasures. Conditioning on the initial mask. The law of the final mask does not depend on $\eta$. The coupling for both sampling rules. The two directional derivative bounds. | Holds |
| Section 1.1 and Appendix A | The determinant $-t/4$ in the projection example. Invertibility of the differences of $0,I_t,C$, and the entry sizes of the resulting frames. | Holds |

## External results

| Source | Extent of this check |
|---|---|
| Kline, version 1.1.0, Sections 2–3 | Read for the exact statements and hypotheses used here. The proofs were not re-examined. |
| Blanchi, Theorem 1.1 | Statement and hypotheses matched to the use in (8). The proof was not re-examined. |
| Bandeira, Boedihardjo and van Handel, Corollary 2.2 and Lemma 2.5 | Statements matched to (5). |
| Candès and Tao, conditions A1, A2 and Theorem 1.2 | Statements matched to (1) and to the comparison table. |

The finite checks were rerun with `make verify` on `d31e37a` and matched the saved output. They do not test the asymptotic estimates.

## Findings

| Type | Finding | Disposition |
|---|---|---|
| Documentation | The paper did not mention that Donoho, Gavish and Montanari ([arXiv v1, p. 12](https://arxiv.org/abs/1302.2331v1)) wrote that entrywise measurements lead to "a phase transition at a different location", citing simulations of Tanner and Wei. The author's predecessor paper quotes it. | Section 1 and the README now quote it, credit the simulations and say that the result does not bound the distance from the limit at a given $n$. |
| Documentation | The statement of Proposition 6 relied on hypotheses given only in the text before it. | The hypotheses on $U$, $V$ and $M$ are now in the statement. |
| Documentation | Section 1 named no open questions and did not point to the reusable estimate. | Two paragraphs were added. They state no new theorem. |

The title, the abstract and the opening of Section 1 were also rewritten. No theorem, hypothesis or proof step changed. The new text then had a separate claims check against the theorem statements and the cited sources. It found one sentence in Section 1 that omitted the incoherence parameter, and several imprecise descriptions of earlier work and of Proposition 6. All were corrected. A later review of commit `d4e267e` noted that an open question added to Section 1, on the sharp constant at rank $o(n)$, has a negative answer at rank one. The question now asks for growing rank and a bounded incoherence parameter, and the paper gives a family of examples showing that some restriction of each kind is needed. A second claims check covered all text added since `d31e37a`. It found no false statement and led to small corrections of wording.
