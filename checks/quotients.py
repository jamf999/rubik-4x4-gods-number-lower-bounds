"""Quotients of the corner states: Tables 7 and 14, the two larger families of Section 5.3, and the rows of Table 11
that record only corners.

usage: python3 quotients.py METRIC WORKDIR        (after corner_counts.py METRIC WORKDIR)

The searches use the values W_d/F in double precision; the integers of Table 14 are computed from scratch, by the
recurrence on the quotient itself.
"""
import itertools
import os
import sys
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction
from math import log

import numpy as np

import cube
from cube import F, N, NC, PERMS, TWISTS

DECISIVE = {"BTM": 29, "SSTM": 32, "OBTM": 34}
W = None                                                    # W_d/F as an array of 5040 x 729


def load(path):
    global W
    W = np.load(path).reshape(5040, 729)


# ---------------------------------------------------------------- first family: colours of the places, all twists
def colourings():
    """the 877 partitions of the seven corners, as tuples of colours"""
    def extend(c):
        if len(c) == 7:
            yield tuple(c)
        else:
            for k in range(max(c, default=-1) + 2):
                yield from extend(c + [k])
    return list(extend([]))


def shape(c):
    return tuple(sorted((c.count(k) for k in set(c)), reverse=True))


def row_groups(key):
    """order of the 5040 rows and the beginnings of the groups with equal key"""
    order = np.argsort(key, kind="stable")
    k = key[order]
    return order, np.flatnonzero(np.r_[True, k[1:] != k[:-1]])


def colour_ratio(job):
    """smallest ratio of words to positions; `shift` changes the reference place at every corner"""
    colour, shift = job
    order, first = row_groups((np.array(colour)[PERMS] * 7**np.arange(7)).sum(1))
    V = W
    if any(shift):
        s = np.array(shift)
        codes = {}
        columns = np.empty((5040, 729), np.int64)           # column t of the shifted table is column t - shift(y)
        for i, u in enumerate(map(tuple, s[PERMS].tolist())):
            if u not in codes:
                codes[u] = cube.twist_code(TWISTS - np.array(u))
            columns[i] = codes[u]
        V = np.take_along_axis(W, columns, 1)
    return np.add.reduceat(V[order], first, axis=0).min() / (5040 // len(first)), colour, shift, len(first) * 729


def symmetric_representatives(cs):
    """one colouring from each class under the six symmetries of the cube that fix the corner (0,0,0)"""
    acts = [[cube.FREE.index(tuple(c[i] for i in s)) for c in cube.FREE] for s in itertools.permutations(range(3))]
    canon = lambda c: tuple({x: i for i, x in enumerate(dict.fromkeys(c))}[x] for x in c)
    return sorted({min(canon([c[i] for i in s]) for s in acts) for c in cs})


# ---------------------------------------------------------------- second family: j corners with twist, k by place
def piece_ratios(j, k):
    out = []
    for J in itertools.combinations(range(7), j):
        code = (TWISTS[:, J] * 3**np.arange(j)).sum(1) if j else np.zeros(729, int)
        V = W @ np.eye(3**j)[code]                          # sum over the twists that are not recorded
        for K in itertools.combinations([i for i in range(7) if i not in J], k):
            order, first = row_groups((PERMS[:, J + K] * 7**np.arange(j + k)).sum(1))
            classes = len(first) * 3**j
            out.append((np.add.reduceat(V[order], first, axis=0).min() / (NC // classes), J, K, classes))
    return out


# ---------------------------------------------------------------- exact integers, by the recurrence on the quotient
TURNS = [tuple(x.tolist() for x in cube.corner_turn(a)) for a in range(3)]


def explore(start, step):
    states, number, T = [start], {start: 0}, [[], [], []]
    for s in states:
        for a in range(3):
            t = step(s, *TURNS[a])
            if t not in number:
                number[t] = len(states)
                states.append(t)
            T[a].append(number[t])
    return [np.array(t) for t in T]


def exact(job):
    metric, d, what, x, y = job
    if what == "colours":                                   # the entries (colour of y_i, t_i); gamma_a acts from the right
        T = explore(tuple((c, 0) for c in x), lambda s, to, tw: tuple((s[to[i]][0], (s[to[i]][1] + tw[i]) % 3) for i in range(7)))
    else:                                                   # (y_i, t_i) for i in J and y_i for i in K; gamma_a acts from the left
        T = explore((tuple((i, 0) for i in x), y), lambda s, to, tw: (tuple((to[i], (t + tw[i]) % 3) for i, t in s[0]), tuple(to[i] for i in s[1])))
    counts = cube.words_by_state(T, 0, cube.corner_coefficients(metric), (d,), object)[d]
    assert sum(counts) == cube.total_words(metric, d)
    return len(counts), min(counts)


def main(metric, work):
    d = DECISIVE[metric]
    path = lambda d: os.path.join(work, "W_%s_%d.npy" % (metric, d))
    if metric != "OBTM":
        with ProcessPoolExecutor(6, initializer=load, initargs=(path(d),)) as pool:
            print("%s d=%d: all colourings, reference places on the faces orthogonal to the axis 0 (Table 7)" % (metric, d))
            table = {}
            for r in pool.map(colour_ratio, [(c, (0,) * 7) for c in colourings()], chunksize=8):
                table.setdefault(shape(r[1]), []).append(r)
            for s, rs in sorted(table.items(), key=lambda t: (t[1][0][3], t[0])):
                print("  %-20s classes %8d  colourings %3d  smallest ratio %.6f  below 1: %3d" % (",".join(map(str, s)), rs[0][3], len(rs), min(rs)[0], sum(r[0] < 1 for r in rs)))
            print("%s d=%d: reference places chosen freely" % (metric, d), flush=True)
            for s in ((7,), (6, 1), (5, 2)) + (((4, 3), (5, 1, 1)) if metric == "SSTM" else ()):
                jobs = [(c, t) for c in symmetric_representatives([c for c in colourings() if shape(c) == s]) for t in itertools.product(range(3), repeat=7)
                        if all(t[c.index(k)] == 0 for k in set(c))]
                rs = list(pool.map(colour_ratio, jobs, chunksize=8))
                print("  %-20s classes %8d  choices up to symmetry %5d  smallest ratio %.6f" % (",".join(map(str, s)), rs[0][3], len(rs), min(rs)[0]), flush=True)
            print("%s d=%d: j corners with twist and k by their places" % (metric, d))
            load(path(d))
            best = {}
            for j in range(5):
                for k in range(8 - j):
                    if 3**j * len(np.unique(PERMS[:, :j + k] @ 7**np.arange(j + k))) <= 68040:
                        rs = piece_ratios(j, k)
                        best[j, k] = min(rs)
                        print("  j=%d k=%d  classes %6d  choices %3d  smallest ratio %.6f" % (j, k, rs[0][3], len(rs), min(rs)[0]))
            jobs = [(metric, d, "colours", min(table[s])[1], None) for s in ((7,), (6, 1), (5, 2), (4, 3), (4, 2, 1))]
            jobs += [(metric, d, "pieces", best[t][1], best[t][2]) for t in ((2, 3), (3, 2))]
            print("%s d=%d: exact integers for the best choices (Table 14)" % (metric, d), flush=True)
            for (n, low), job in sorted(zip(pool.map(exact, jobs), jobs)):
                print("  classes %6d  %-8s %-45s  %d  ratio %.6f" % (n, job[2], str(job[3:]), low, Fraction(low * n, N)))
    d += 1
    load(path(d))
    R = float(Fraction(cube.total_words(metric, d), N))
    print("%s d=%d: rows of Table 11 that record only corners" % (metric, d))
    for j, k in ((0, 7), (3, 0), (4, 0), (5, 0), (6, 1)):
        rs = piece_ratios(j, k)
        r = min(rs)[0]
        print("  j=%d k=%d  classes %7d  choices %3d  smallest ratio %.4f  rho %.4f  -ln rho %.4f" % (j, k, rs[0][3], len(rs), r, r / R, -log(r / R)))


if __name__ == "__main__":
    main(sys.argv[1], sys.argv[2])
