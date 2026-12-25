#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
ulimit -c 0
export OMP_NUM_THREADS=14 OMP_THREAD_LIMIT=14 OMP_DYNAMIC=FALSE
mode=${1:-normal}
cc=(g++ -std=c++17 -O3 -ffp-contract=off -fno-fast-math -fopenmp)
case "$mode" in
  audit) cc+=(-DSTANDARD_NEXT -fsanitize=undefined,float-cast-overflow -fno-sanitize-recover=all -D_GLIBCXX_ASSERTIONS) ;;
  normal) ;;
  *) exit 2 ;;
esac
base="$PWD"
if [[ -d ../../tmp ]]; then
    parent=$(cd ../../tmp && pwd)
else
    parent="$PWD"
fi
dir=$(mktemp -d "$parent/seventeen.XXXXXXXX")
export HOME="$dir" TMPDIR="$dir" TMP="$dir" TEMP="$dir" XDG_CACHE_HOME="$dir"
trap 'rm -rf -- "$dir"' EXIT
cp cap.txt motions.txt weights.txt cert.txt moves.txt "$dir"
echo "SeventeenClean $mode"
cd "$dir"
for kind in ordinary marked; do
    extra=()
    if [[ $kind == marked ]]; then extra+=(-DMARKED); fi
    echo "Checking $kind"
    for prog in cap spectrum16 repair16; do
        "${cc[@]}" "${extra[@]}" "$base/$prog.cpp" -o "$prog"
        "./$prog" < cap.txt
    done
    echo "Elapsed $SECONDS seconds"
done
"${cc[@]}" "$base/radial17.cpp" -o radial17
./radial17 cert.txt moves.txt radial17.dat
./radial17 outer.bin
echo "Elapsed $SECONDS seconds"
"${cc[@]}" "$base/scan.cpp" -o cover17_3d
code=0
./cover17_3d cert.txt radial17.dat outer.bin "$base/recipe.txt" || code=$?
if [[ $code == 3 && -f remaining.txt ]]; then
    cp remaining.txt "$base/remaining-$mode.txt"
fi
echo "Total $SECONDS seconds"
exit "$code"
