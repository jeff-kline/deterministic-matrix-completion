.PHONY: paper check verify
PDFLATEX ?= pdflatex
SHA256 ?= $(if $(shell command -v sha256sum),sha256sum,shasum -a 256)
export TEXINPUTS = paper/:
export SOURCE_DATE_EPOCH = 1798133860
export FORCE_SOURCE_DATE = 1
export TZ = UTC

paper:
	@mkdir -p build
	@for iteration in 1 2 3; do $(PDFLATEX) -halt-on-error -interaction=batchmode -output-directory=build paper/main.tex || exit 1; done
	@grep -Ei 'undefined|overfull|rerun (to|latex)|label\(s\) may have changed|please \(re\)run' build/main.log; test $$? -eq 1
	cp build/main.pdf paper/main.pdf

check:
	@.venv/bin/python checks/half_rank.py
	@.venv/bin/python checks/identities.py
	@.venv/bin/python checks/threshold.py

verify: MANIFEST.sha256
	@set -e; \
	output=$$(mktemp); \
	trap 'rm -f "$$output"' EXIT; \
	$(MAKE) --no-print-directory check > "$$output"; \
	diff -u evidence/checks.txt "$$output"; \
	echo "Checks match evidence/checks.txt"
	$(SHA256) -c MANIFEST.sha256
