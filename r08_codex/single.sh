#!/usr/bin/env bash
set -euo pipefail
cd "${BUILD:-lean}"
export LEAN_PATH="$PWD"
case "$1" in
  check)
    test -s lake-manifest.json
    test -s "$2.olean"
    exec taskset -c 0 lake env leanchecker -v "$2";;
  build)
    exec taskset -c 0 lake env lean -j1 -M960 -s 32768 -o "$2.olean" "$2.lean";;
  *) exit 2;;
esac
