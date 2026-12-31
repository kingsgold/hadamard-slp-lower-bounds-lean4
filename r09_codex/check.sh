#!/bin/bash
set -euo pipefail
cd lean
export LEAN_PATH="$PWD"
for m in "$@"; do
  lean -j1 -M960 -o "$m.olean" "$m.lean"
done
