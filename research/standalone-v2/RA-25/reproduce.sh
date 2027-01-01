#!/usr/bin/env bash
# Nima Sahraneshinsamani
set -euo pipefail
cd "$(dirname "$0")"
export OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 OMP_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1 MPLBACKEND=Agg
mkdir -p .build
for f in checks/*.py; do python3 "$f"; done
python3 experiment.py
python3 extra.py
python3 figures.py
id=RA-25
for pass in 1 2; do
  pdflatex -halt-on-error -interaction=nonstopmode -output-directory=.build "$id.tex" >".build/pass-$pass.log"
done
cp ".build/$id.pdf" .
