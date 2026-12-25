# Release record

**Current verdict: NOT YET ADMITTED.** Version 1.0.0 release candidate. Prepared 24 December 2026 by Jeffery Kline. Independent expert review is pending. Admission under the [public research standard](https://jeff-kline.github.io/posts/research-program/index.html) is a release decision. It does not certify correctness or priority.

## The sharp threshold for nuclear-norm completion of strongly incoherent matrices

| Gate | Status | Evidence and limits |
|---|---|---|
| P1 · Prior work and credit | PARTIAL | [Search and comparison](audit/P1-SEARCH-LOG.md). Theorems 1 and 2 extend [Kline, version 1.1.0, Theorems 1 and 2](https://doi.org/10.5281/zenodo.25587756) from independent Haar frames to fixed strongly incoherent sequences. The curves are inherited. A second search found no earlier result for fixed matrices and added credit for earlier statements about entry sampling. A rescan the same day covered the two citation searches that had failed, using other indexes, and found nothing new. Google Scholar was not searched, and one citation index refused the request. On 24 December 2026 the author accepted this gate as PARTIAL, with these limits. |
| A1 · Claims and evidence | PASS for the candidate | [Review findings and dispositions](audit/README.md) and a [second proof review](audit/PROOF-REVIEW-2.md) by a different AI system. The revised Proposition 8 is restricted to the pilots constructed in Proposition 5. The proof uses the cited external results. The finite checks have a separate, narrower scope. |
| R1 · Reproduction and archive | PARTIAL | [Build and checks](VERIFICATION.md), [recorded output](evidence/checks.txt), [manifest](MANIFEST.sha256), [citation](CITATION.cff) and [correction policy](CORRECTIONS.md). No release tag, permanent archive or DOI has been issued for this candidate. |

The [repository](https://github.com/jeff-kline/deterministic-matrix-completion) has been public since 24 December 2026 and is maintained by the author. The candidate consists of the paper and its finite checks. It includes no formal proof. Any later release would use the Zenodo GitHub integration, with the version DOI recorded after the deposited archive is verified.
