#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p build
export SOURCE_DATE_EPOCH=1797638400 FORCE_SOURCE_DATE=1
for pass in 1 2 3; do
  pdflatex -interaction=nonstopmode -halt-on-error -output-directory=build paper.tex >build/run.log || { tail -40 build/run.log; exit 1; }
done
if grep -E 'Overfull|undefined|Warning:' build/paper.log; then exit 1; fi
cp build/paper.pdf paper.pdf
