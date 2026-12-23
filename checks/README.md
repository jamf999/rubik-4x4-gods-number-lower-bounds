# Programs behind the computed numbers

These programs recompute the principal numbers that the paper labels as computations; the exceptions are listed
at the end. The theorems do not depend on them: those are proved in Lean, in `../lean`. Nothing here reads or
changes other files of the project.

Requirements: Python 3 with NumPy, and a C compiler that is called `cc`. Only `quarter_counts.c` needs more: a
compiler with blocks (`-fblocks`) and Grand Central Dispatch, such as `cc` on macOS.

    ./run_all.sh

runs the programs in the table and writes the results to `output/`. This takes about 10 minutes on a laptop with
ten cores and at most 4 GB of memory. The files that are in `output/` now come from such a run. The step with
`quarter_counts.c` comes last: with a compiler that cannot build it the script stops there, after all other
results have been written.

| program | what it computes | result in `output/` |
|---|---|---|
| `cube.py` | the model of the cube and the recurrence (4.1); used by all other Python programs | |
| `corner_counts.py` | Tables 5, 6, 8 and 13, Computations 4.6, 6.1 and 6.5, check of Proposition 4.5 (exact integers, except Table 8) | `corner_counts.txt` |
| `quotients.py` | Tables 7 and 14 (the latter in exact integers), the searches of Section 5.3, the rows of Table 11 that record only corners | `quotients.txt` |
| `partitions.py` with `product.c`, `one_piece.c`, `parallel.h` | Tables 10 and 11, except for one row of Table 11 (see below); comparisons with all words of small cost, applied to the cube (Appendix B) | `partitions*.txt` |
| `other_numbers.py` | Tables 3 and 4, the commutators of Lemma 2.2, the numbers in Sections 4.4, 6.3, 6.5 and 9, Computation 7.4 | `other_numbers.txt` |
| `windows.py` | Remark 3.6 for windows of 3 and 4 moves | `windows.txt` |
| `symmetric_positions.py` | the eight positions of Section 9.2 that are invariant under all symmetries, with solutions | `symmetric_positions.txt` |
| `quarter_model.py` | checks for single-slice quarter turns (Section 4.5, Appendix B): the signs of the turns, all words of cost at most 4 applied to the cube, the plain counts | `py_checks.txt` |
| `quarter_counts.c` | Computation 4.7, the minimum for single-slice quarter turns, in exact integers | `c_quarter.txt` |

The solutions of the symmetric positions are verified here but were originally found by a separate search.

## What `run_all.sh` does not cover

**One row of Table 11: the place of 1 wing and the places of two opposite centre colours (17,651,304 classes).**
This row was computed separately, with the following call of the counting routine in `partitions.py`. Run it in
this directory.

```sh
export tmpdir=$(mktemp -d)
cc -O3 -o "$tmpdir/product" product.c -lm -lpthread
python3 -B - <<'EOF'
import os
import partitions as p
choices = p.representatives(
    [[(w,), tuple(p.COLOURS[i] + p.COLOURS[i+1])]
     for w in p.NEAR for i in (0, 2, 4)], p.unordered)
for metric in p.DEPTH:
    results = [p.count(os.environ["tmpdir"], metric, p.Set(list(k)),
                       p.Tuple(w), p.CORES) for w, k in choices]
    p.show("one wing and two opposite centre colours", metric, results)
EOF
```

The smallest ratios are 48.2923 in BTM, 40.3751 in SSTM and 1.7639 in OBTM, in agreement with the table.

**All 24 wings and all six colours (Section 6.4, Appendix B).** `run_all.sh` computes Table 10 for one wing and
one colour. With the option `--all`, `python3 partitions.py METRIC one WORKDIR --all` repeats this for all of them;
`WORKDIR` is an existing directory for temporary files.

**The second computation of the minimum for quarter turns (Appendix B).** It needs only Python and NumPy:

```sh
tmpdir=$(mktemp -d)
for i in 0 1 2; do python3 quarter_model.py . prime $i "$tmpdir"; done
python3 quarter_model.py . combine "$tmpdir"
```

**Not recomputed here:**

- the values for windows of 6 moves in Remark 3.6, which come from a single program run described in the paper;
- the growth rates for SSTM and OBTM in Section 6.5 (`other_numbers.py` computes those for BTM);
- the integers Y_d in Table 13 (`other_numbers.py` prints only their ratio to the minimum of W_d).
