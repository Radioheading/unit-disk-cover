#!/bin/bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
ulimit -c 0
export TMPDIR="$PWD" TEMP="$PWD" TMP="$PWD" HOME="$PWD" XDG_CACHE_HOME="$PWD"
export OMP_NUM_THREADS=14 OMP_THREAD_LIMIT=14 OMP_DYNAMIC=FALSE
flags=(-std=c++17 -O3 -fopenmp -ffp-contract=off -fno-fast-math -Wall -Wextra)
case "${1:-}" in
    audit) flags+=(-DSTANDARD_NEXT -D_GLIBCXX_ASSERTIONS -fsanitize=undefined,float-cast-overflow -fno-sanitize-recover=all) ;;
    "") ;;
    *) echo 'usage: bash verify.sh [audit]' >&2;exit 2;;
esac
g++ "${flags[@]}" radial.cpp -o radial
g++ "${flags[@]}" cover.cpp -o cover
./radial
./cover
