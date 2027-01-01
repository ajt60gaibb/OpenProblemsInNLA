#!/usr/bin/env bash
# Nima Sahraneshinsamani
set -eu
cd "$(dirname "$0")"
export OMP_NUM_THREADS=1 MKL_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
mkdir -p results
for f in checks/*/*.py; do
  key=${f#checks/}
  echo "Testing $key"
  python3 "$f" >"results/${key/\//-}.txt"
done
