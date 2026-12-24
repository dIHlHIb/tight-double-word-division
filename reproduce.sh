#!/bin/sh
# Reproduces every number of the paper that comes from this package.
# Needs a C11 compiler and Python 3.9 or later. Typically under a minute.
set -eu
cd "$(dirname "$0")"
export LC_ALL=C PYTHONDONTWRITEBYTECODE=1
: "${CC:=cc}"
d=$(mktemp -d)
trap 'rm -f "$d/native" "$d/output"; rmdir "$d"' EXIT
"$CC" -std=c11 -O2 -fno-fast-math -ffp-contract=off native.c -lm -o "$d/native"
"$d/native" < vectors.csv > "$d/output"
python3 -B check.py "$d/output"
