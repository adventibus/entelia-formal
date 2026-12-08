# Render the Entelia paper: `make` builds the PDF, `make rebuild` renders from a clean state,
# `make clean` removes build files, `make distclean` also removes the PDF (tracked: rebuild before committing).

PAPER   := entelia-machine-paper
BUILD   := build
LATEXMK := latexmk
FLAGS   := -pdf -interaction=nonstopmode -halt-on-error -file-line-error -outdir=$(BUILD)

.PHONY: all pdf rebuild clean distclean

all: pdf

pdf: $(PAPER).pdf

$(PAPER).pdf: $(PAPER).tex
	$(LATEXMK) $(FLAGS) $<
	cp $(BUILD)/$(PAPER).pdf $@

rebuild: distclean pdf

clean:
	rm -rf $(BUILD)

distclean: clean
	rm -f $(PAPER).pdf
