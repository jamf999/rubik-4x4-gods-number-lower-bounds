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
echo "finished; the results are in output/"
