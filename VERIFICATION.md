# Verification

The checks cover finite identities, examples, and a numerical illustration of the threshold formula. Their scope excludes the probabilistic estimates and asymptotic limits.

## Reproduction

From the root of an untouched checkout, create a local virtual environment and verify the release before rebuilding the paper. The recorded run used Python 3.9.6 and GNU Make 3.81. The scripts use only the standard library and require assertions enabled.

```sh
python3 -m venv --without-pip .venv
.venv/bin/python -c 'import sys; sys.exit(sys.prefix == sys.base_prefix)'
make verify
```

`make check` runs all three scripts through `.venv/bin/python`. `make verify` runs those checks, compares their output byte for byte with [the saved output](evidence/checks.txt), and checks every file listed in [the manifest](MANIFEST.sha256) using `sha256sum` or `shasum -a 256`. A missing manifest, failed check, output difference, or checksum mismatch causes verification to fail.

## Rebuilding the paper

Run `make paper` separately after verification. It replaces `paper/main.pdf` with the rebuilt PDF. Different TeX versions can change the PDF hash recorded in the manifest. The living PDF differs from the tagged one only in its title block, which now shows the version, the DOI and the date of first release, and in its section "Release history". The tagged PDF has SHA-256 `d70244063c8f3ae17dd0d77a940e343d6a7142fa4e41e832f52496b4652a453f`, and `make paper` on the Zenodo archive reproduces it.

The build requires `pdflatex`, `glyphtounicode.tex`, and the packages `amsmath`, `amssymb`, `amsthm`, `mathtools`, `booktabs`, `microtype`, `geometry`, `xcolor`, and `hyperref`. The recorded compiler is pdfTeX 3.141592653-2.6-1.40.22 (TeX Live 2021/MacPorts 2021.58693_2). The Makefile runs three LaTeX passes and checks the final log for undefined references, overfull boxes, and requests to rerun LaTeX.

## Lean formalization

Run `make lean` to build the formalization in `lean/` (Lean v4.36.0, Mathlib pinned in `lean/lake-manifest.json`) through the same script as CI, `lean/scripts/build.sh`, which fails on any warning. The target then prints the axioms of every declaration listed in `lean/SICompletionAudit.lean` and compares the report with [`evidence/lean-axioms.txt`](evidence/lean-axioms.txt), printing a MATCH line. It needs a Lean installation and downloads the compiled Mathlib. It is separate from `make verify`.

The saved report lists 67 declarations, each depending only on `propext`, `Classical.choice` and `Quot.sound`. It was taken from [GitHub Actions run 51799747306](https://github.com/jeff-kline/deterministic-matrix-completion/actions/runs/51799747306) (commit 95b6a62, branch `lean`). [Run 51800847052](https://github.com/jeff-kline/deterministic-matrix-completion/actions/runs/51800847052) (commit 502953a, which changes only comments) also passed with 67 lines. [Run 51803307113](https://github.com/jeff-kline/deterministic-matrix-completion/actions/runs/51803307113) built the tagged commit 65d641a and printed the same 67 lines. All three builds reported 0 `sorry` and 0 warnings. The Lean files here differ from commit 502953a only in the package version number and the added `lean/README.md`. The `make lean` target itself has not been run separately; CI runs the same build script and audit file.

## What the checks establish

- `checks/half_rank.py` uses integer Walsh transforms to verify all six basis pairs in the half-rank construction at three finite dimensions.
- `checks/identities.py` checks scalar identities, projection perturbations, interpolation maps, and thinnings using exact rational arithmetic. It also checks forced-bit identities in rational arithmetic and in complex floating point with tolerance `1e-11`.
- `checks/threshold.py` illustrates equation (2) at half rank. It uses 40 bisections with closed-form tail moments and compares the first two excess moments with midpoint quadrature over 10,000 panels. The absolute tolerance for each moment is `1e-8`.
