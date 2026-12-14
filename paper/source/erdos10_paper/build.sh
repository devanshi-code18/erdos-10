#!/bin/bash
export PERL5LIB=/tmp/tex/perl5lib PATH=/tmp/tex/tl/bin/x86_64-linux:$PATH
cd /tmp/paper
pdflatex -interaction=nonstopmode main.tex > build.log 2>&1
pdflatex -interaction=nonstopmode main.tex > build.log 2>&1
pdflatex -interaction=nonstopmode main.tex > build.log 2>&1
grep -n "^!\|Undefined\|undefined\|Citation.*undefined\|multiply" build.log | sort -u | head -40
grep -c "Overfull" build.log
ls -la main.pdf 2>/dev/null; grep -o "Output written.*" build.log
