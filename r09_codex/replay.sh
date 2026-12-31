#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export PATH="$HOME/.cargo/bin:$HOME/.elan/bin:$HOME/.local/bin:$PATH"
export R730XD_SLOT_DIR="$PWD/slots" TMPDIR="$PWD/scratch"
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
export ELAN_TOOLCHAIN=leanprover/lean4:v4.36.0
unset LEAN_NUM_THREADS
exec env OMP_NUM_THREADS=1 nice -n 10 taskset -c 0 python3 -B audit.py
