# Programs behind the computed numbers

These programs recompute the numbers that the paper labels as computations. The theorems do not depend on
them: those are proved in Lean, in `../../lean`. Nothing here reads or changes other files of the project.

Requirements: Python 3 with NumPy, and a C compiler that is called `cc`.

    ./run_all.sh

runs everything and writes the results to `output/`. This takes about 10 minutes on a laptop with ten cores
and at most 4 GB of memory. The files that are in `output/` now come from such a run.

| program | what it computes | result in `output/` |
|---|---|---|
| `cube.py` | the model of the cube and the recurrence (4.1); used by all other programs | |
| `corner_counts.py` | Tables 5, 6, 8 and 13, Computations 4.6, 6.1 and 6.5, check of Proposition 4.5 (exact integers, except Table 8) | `corner_counts.txt` |
| `quotients.py` | Tables 7 and 14 (the latter in exact integers), the searches of Section 5.3, the rows of Table 11 that record only corners | `quotients.txt` |
| `partitions.py` with `product.c`, `one_piece.c`, `parallel.h` | Tables 10 and 11; comparisons with all words of small cost, applied to the cube (Appendix B) | `partitions*.txt` |
| `other_numbers.py` | Tables 3 and 4, the commutators of Lemma 2.2, the numbers in Sections 4.4, 6.3, 6.5 and 9, Computation 7.4 | `other_numbers.txt` |
| `windows.py` | Remark 3.6 for windows of 3 and 4 moves | `windows.txt` |
| `symmetric_positions.py` | the eight positions of Section 9.2 that are invariant under all symmetries, with solutions | `symmetric_positions.txt` |

The values for windows of 6 moves in Remark 3.6 are not recomputed here: they come from `lower/shortlex.cpp`, with
the output in `results/lower_btm_window6.log`. The solutions of the symmetric positions were found by the search in
`symmetry/`; here they are only verified.
