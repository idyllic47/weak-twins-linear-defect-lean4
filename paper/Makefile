PDFLATEX ?= pdflatex
FLAGS = -interaction=nonstopmode -halt-on-error

.PHONY: all clean
all: weak_twins.pdf

weak_twins.pdf: weak_twins.tex
	$(PDFLATEX) $(FLAGS) $<
	$(PDFLATEX) $(FLAGS) $<

clean:
	$(RM) weak_twins.aux weak_twins.log weak_twins.out weak_twins.toc weak_twins.fls weak_twins.fdb_latexmk weak_twins.synctex.gz
