#!/bin/sh
set -eu
export LC_ALL=C PYTHONDONTWRITEBYTECODE=1
d=$(mktemp -d ./test.XXXXXX)
export TMPDIR="$PWD/${d#./}"
cleanup_reproduction() {
    rm -f "$d/second" "$d/output" "$d/xcrun_db"
    rmdir "$d"
}
trap cleanup_reproduction EXIT
cc -O2 -std=c11 -ffp-contract=off -fno-fast-math independent.c -lm -o "$d/second"
"$d/second" > "$d/output"
cat "$d/output"
python3 -B check.py "$d/output"
