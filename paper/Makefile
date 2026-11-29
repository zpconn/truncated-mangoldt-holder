PDF := main.pdf
SUBMISSION := arxiv-submission.tar.gz

all: $(PDF)

$(PDF): main.tex
	latexmk -pdf -interaction=nonstopmode -halt-on-error main.tex

# Flat TeX-only archive ready for arXiv or Hexagon Math upload (no Lean code bundled).
submission: $(SUBMISSION)

$(SUBMISSION): main.tex 00README.json
	tar -czf $(SUBMISSION) main.tex 00README.json

clean:
	latexmk -C
	rm -f $(SUBMISSION)

.PHONY: all submission clean
