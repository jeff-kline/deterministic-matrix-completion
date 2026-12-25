# Release record

**Current verdict: ADMITTED.** Version 1.0.0, 25 December 2026. Jeffery Kline. Independent expert review is pending. Admission under the [public research standard](https://jeff-kline.github.io/posts/research-program/index.html) is a release decision. It does not certify correctness or priority.

## The sharp threshold for nuclear-norm completion of strongly incoherent matrices

| Gate | Status | Evidence and limits |
|---|---|---|
| P1 · Prior work and credit | PARTIAL | [Search and comparison](audit/P1-SEARCH-LOG.md). Theorems 1 and 2 extend [Kline, version 1.1.0, Theorems 1 and 2](https://doi.org/10.5281/zenodo.25587756) from independent Haar frames to fixed strongly incoherent sequences. The curves are inherited. A second search found no earlier result for fixed matrices and added credit for earlier statements about entry sampling. A rescan the same day covered the two citation searches that had failed, using other indexes, and found nothing new. A search of Lean code on 24 and 25 December 2026 found earlier formalizations of some steps, which the README credits. Google Scholar was not searched, and one citation index refused the request. On 24 December 2026 the author accepted this gate as PARTIAL, with these limits. |
| A1 · Claims and evidence | PASS | [Review findings and dispositions](audit/README.md) and a [second proof review](audit/PROOF-REVIEW-2.md) by a different AI system. The revised Proposition 8 is restricted to the pilots constructed in Proposition 5. The proof uses the cited external results. The finite checks have a separate, narrower scope. The Lean formalization covers the parts listed in the [README](README.md#lean-formalization). A [review of its statements](audit/lean-fidelity.md) and a [check of the wording about it](audit/lean-prose-check.md) found no must-fix item. |
| R1 · Reproduction and archive | PASS | [Build and checks](VERIFICATION.md), [recorded output](evidence/checks.txt), [Lean axiom report](evidence/lean-axioms.txt), [manifest](MANIFEST.sha256), [citation](CITATION.cff) and [correction policy](CORRECTIONS.md). The checks and `make paper` were repeated on the extracted Zenodo archive, and the PDF is byte-identical to the tagged one. Tag, archive and DOI: see Publication below. |

The [repository](https://github.com/jeff-kline/deterministic-matrix-completion) has been public since 24 December 2026 and is maintained by the author. The release consists of the paper, its finite checks and a Lean 4 formalization of parts of the proof. The archive route is the Zenodo GitHub integration.

**Publication.**
- GitHub published v1.0.0 on 25 December 2026. The annotated tag `v1.0.0` (tag object 9b9f25c, tagger the author's GitHub noreply identity) points to commit 65d641ad84c44f7f05327c54238c22fa2cfe4978. [Release](https://github.com/jeff-kline/deterministic-matrix-completion/releases/tag/v1.0.0)
- Zenodo record 25633180: version DOI [10.5281/zenodo.25633180](https://doi.org/10.5281/zenodo.25633180), all versions [10.5281/zenodo.25633179](https://doi.org/10.5281/zenodo.25633179). Title, creator, version v1.0.0, date, license GPL-3.0 and resource type match, and both DOIs resolve.
- The Zenodo file `jeff-kline/deterministic-matrix-completion-v1.0.0.zip` (495959 bytes, MD5 c969689ea899b040156ccb3633cf184d, SHA-256 075177456dde0ca73b7b105dc229d1a4c3a74cece4e1d0dd18416ab236d36ac7) is byte-identical to the GitHub `zipball/v1.0.0` downloaded twice and pinned before the release. As a secondary check, `git archive v1.0.0` gave identical bytes twice; it is not expected to equal the provider zipball.
- `make verify` and `make paper` pass on the extracted Zenodo archive. `make lean` was not rerun there; CI built the same files on the tagged commit.
- Site entry: [jeff-kline.github.io](https://jeff-kline.github.io/#project-deterministic-matrix-completion), commit 5e79887, deployed and read back on 25 December 2026, with the repository link and the version DOI.
