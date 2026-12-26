#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
ulimit -c 0
export TMPDIR="$PWD" TEMP="$PWD" TMP="$PWD" HOME="$PWD" XDG_CACHE_HOME="$PWD"
threads="${OMP_NUM_THREADS:-$(nproc 2>/dev/null || echo 14)}"
export OMP_NUM_THREADS="$threads" OMP_THREAD_LIMIT="$threads" OMP_DYNAMIC=FALSE
cxx="${CXX:-g++}"
flags=(-std=c++17 -O3 -fopenmp -ffp-contract=off -fno-fast-math -Wall -Wextra)
case "${1:-}" in
    audit) flags+=(-DSTANDARD_NEXT -D_GLIBCXX_ASSERTIONS -fsanitize=undefined,float-cast-overflow -fno-sanitize-recover=all) ;;
    "") ;;
    *) echo 'usage: bash verify.sh [audit]' >&2; exit 2 ;;
esac
"$cxx" "${flags[@]}" radial.cpp -o radial
"$cxx" "${flags[@]}" cover.cpp -o cover
./radial
./cover
