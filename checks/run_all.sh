#!/bin/bash
# Runs all programs, one after the other, and writes their results to output/.
# It takes about 10 minutes on a laptop with ten cores and uses at most 4 GB of memory at a time.
set -e
cd "$(dirname "$0")"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
mkdir -p output
export PYTHONDONTWRITEBYTECODE=1
metrics="BTM SSTM OBTM"
for m in $metrics; do python3 corner_counts.py $m "$work"; done > output/corner_counts.txt
for m in $metrics; do python3 quotients.py $m "$work"; done > output/quotients.txt
python3 other_numbers.py "$work" > output/other_numbers.txt
for k in 3 4; do python3 windows.py $k; done > output/windows.txt
python3 symmetric_positions.py > output/symmetric_positions.txt
for m in $metrics; do python3 partitions.py $m test "$work"; done > output/partitions_test.txt
for m in $metrics; do python3 partitions.py $m one "$work"; done > output/partitions_one.txt
for m in $metrics; do for part in wings mixed colour large; do python3 partitions.py $m $part "$work"; done; done > output/partitions.txt
# Single-slice quarter turns (Computation 4.7 and Appendix B): checks on the cube itself, then the minimum in exact integers.
# The C program comes last because it needs a compiler with blocks and Grand Central Dispatch, such as cc on macOS;
# README.md describes a way to compute the same minimum with Python and NumPy only.
python3 quarter_model.py . checks > output/py_checks.txt
cc -O3 -fblocks quarter_counts.c -o "$work/quarter_counts"
"$work/quarter_counts" SSTM-q 38 > output/c_quarter.txt
echo "finished; the results are in output/"
