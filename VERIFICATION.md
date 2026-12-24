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

Run `make paper` separately after verification. It replaces `paper/main.pdf` with the rebuilt PDF. Different TeX versions can change the PDF hash recorded in the manifest.

The build requires `pdflatex`, `glyphtounicode.tex`, and the packages `amsmath`, `amssymb`, `amsthm`, `mathtools`, `booktabs`, `microtype`, `geometry`, `xcolor`, and `hyperref`. The recorded compiler is pdfTeX 3.141592653-2.6-1.40.22 (TeX Live 2021/MacPorts 2021.58693_2). The Makefile runs three LaTeX passes and checks the final log for undefined references, overfull boxes, and requests to rerun LaTeX.

## What the checks establish

- `checks/half_rank.py` uses integer Walsh transforms to verify all six basis pairs in the half-rank construction at three finite dimensions.
- `checks/identities.py` checks scalar identities, projection perturbations, interpolation maps, and thinnings using exact rational arithmetic. It also checks forced-bit identities in rational arithmetic and in complex floating point with tolerance `1e-11`.
- `checks/threshold.py` illustrates equation (2) at half rank. It uses 40 bisections with closed-form tail moments and compares the first two excess moments with midpoint quadrature over 10,000 panels. The absolute tolerance for each moment is `1e-8`.
