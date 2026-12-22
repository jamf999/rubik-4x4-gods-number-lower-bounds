"""Counts over the corner states in exact integers: Tables 5, 6, 8 and 13, Computations 4.6, 6.1 and 6.5,
and a check of Proposition 4.5.

usage: python3 corner_counts.py METRIC WORKDIR        (METRIC = BTM, SSTM or OBTM)

The recurrence is evaluated modulo six primes below 2^31, and the integers are recovered with the Chinese remainder
theorem.  WORKDIR receives the values W_d(sigma)/F in double precision, which quotients.py reads.
"""
import os
import sys
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction
from math import prod

import numpy as np

import cube
from cube import F, N, NC


def primes_below(n, count):
    found = []
    while len(found) < count:
        n -= 1
        if all(n % k for k in range(2, int(n**0.5) + 1)):
            found.append(n)
    return found


PRIMES = primes_below(2**31, 6)


def residues(job):
    metric, signed, p = job
    out = cube.words_by_state(cube.corner_tables(), (0, 0), cube.corner_coefficients(metric, signed), cube.DEPTHS[metric], np.int64, p)
    return {d: w.ravel().astype(np.int32) for d, w in out.items()}


def integers(res):
    """residues -> (list of the different integers, array with the number of the integer of each state)"""
    key = res[0].astype(np.int64) << 31 | res[1]
    _, first, which = np.unique(key, return_index=True, return_inverse=True)
    for r in res:                               # the two first residues determine the other ones
        assert (r[first][which] == r).all()
    M = prod(PRIMES)
    unit = [M // p * pow(M // p, -1, p) for p in PRIMES]
    return [sum(int(r[i]) * u for r, u in zip(res, unit)) % M for i in first], which


# ---------------------------------------------------------------- symmetries (Proposition 4.5)
def symmetry_maps():
    """sigma -> sigma^kappa for generators kappa of the group of the 48 symmetries, and sigma -> sigma^-1"""
    number = {p: 3 * i + k for i, c in enumerate(cube.CORNERS) for k, p in enumerate(cube.STICKERS[c])}
    as_perm = lambda f: np.array([number[f(p)] for p in sorted(number, key=number.get)], np.int8)
    rotations = [as_perm(lambda p, a=a: cube.rotate(p, a)) for a in range(3)]
    reflection = as_perm(lambda p: (p[1], p[0], p[2]))
    group, todo = {tuple(range(24))}, [tuple(range(24))]
    while todo:
        g = todo.pop()
        for r in rotations:
            h = tuple(int(r[x]) for x in g)
            if h not in group:
                group.add(h)
                todo.append(h)
    assert len(group) == 24
    by_image = np.array(sorted(group), np.int8)             # row i: the rotation that maps the sticker 0 to i
    assert (by_image[:, 0] == np.arange(24)).all()
    rank = np.zeros((7,) * 7, np.int32)
    rank[tuple(cube.PERMS.T)] = np.arange(5040)

    def index(g):                                           # inverse of `state` for elements that fix the corner 0
        assert (g[:, :3] == [0, 1, 2]).all()
        images = g[:, 3::3]
        return rank[tuple((images // 3 - 1).T)] * 729 + cube.twist_code(images % 3)

    def state(s):
        y, t = cube.PERMS[s // 729], cube.TWISTS[s % 729]
        g = np.empty((len(s), 24), np.int8)
        g[:, :3] = [0, 1, 2]
        for k in range(3):
            g[:, 3 + k::3] = 3 * (y + 1) + (t + k) % 3
        return g

    def conjugate(k, g):                                    # k g k^-1 times the rotation that brings the corner 0 back
        h = k[g[:, np.argsort(k)]]
        rho = by_image[(h == 0).argmax(1)]
        return np.take_along_axis(h, rho.astype(np.int64), 1)

    maps = [np.empty(NC, np.int32) for _ in range(5)]
    for lo in range(0, NC, 200000):
        s = np.arange(lo, min(NC, lo + 200000))
        g = state(s)
        assert (index(g) == s).all()
        for m, k in zip(maps, rotations + [reflection]):
            m[s] = index(conjugate(k, g))
        maps[4][s] = index(np.argsort(g, 1))
    return maps


def number_of_orbits(maps):
    label = np.arange(NC, dtype=np.int32)
    while True:
        new = label
        for m in maps:
            new = np.minimum(new, new[m])
        if (new == label).all():
            return len(np.unique(label))
        label = new


def distances(T):
    """distance from the identity in the 2x2x2 cube, where every turn of a face counts as one move"""
    T = [(y[:, None] * 729 + t).ravel() for y, t in T]
    dist, frontier, k = np.full(NC, -1, np.int8), np.array([0]), 0
    dist[0] = 0
    while len(frontier):
        k += 1
        new = np.unique(np.concatenate([x for t in T for x in (t[frontier], t[t[frontier]], t[t[t[frontier]]])]))
        frontier = new[dist[new] < 0]
        dist[frontier] = k
    return dist


def main(metric, work):
    T = cube.corner_tables()
    dist = distances(T)
    maps = symmetry_maps()
    print("orbits of the 48 symmetries: %d, with inversion: %d" % (number_of_orbits(maps[:4]), number_of_orbits(maps)))
    with ProcessPoolExecutor(6) as pool:
        res = list(pool.map(residues, [(metric, s, p) for s in (False, True) for p in PRIMES]))
    M = prod(PRIMES)
    for d in cube.DEPTHS[metric]:
        W, w = integers([r[d] for r in res[:6]])
        X, x = integers([r[d] for r in res[6:]])
        X = [v - M if v > M // 2 else v for v in X]
        count = np.bincount(w).tolist()
        T_d = cube.total_words(metric, d)
        assert sum(v * c for v, c in zip(W, count)) == T_d
        assert all((w[m] == w).all() for m in maps)
        low = min(W)
        deficit = sum((F - v) * c for v, c in zip(W, count) if v < F)
        print("\n%s d=%d" % (metric, d))
        print("  T_d                      %d   R_d = %.6g" % (T_d, Fraction(T_d, N)))
        print("  min W_d                  %d   /F = %.6f   at %d states" % (low, Fraction(low, F), count[W.index(low)]))
        lowest = np.flatnonzero(w == W.index(low))
        cls = lowest[:1]
        while len(cls) < len(new := np.unique(np.concatenate([cls] + [m[cls] for m in maps]))):
            cls = new
        print("  these states             the first one has the number %d; they form one class under the symmetries and inversion: %s" % (lowest[0], np.array_equal(cls, lowest)))
        print("  states with W_d < F      %d   sum of F-W_d over them %d   share of positions %.4f %%"
              % (sum(c for v, c in zip(W, count) if v < F), deficit, 100 * Fraction(deficit, N)))
        print("  different values         %d, invariant under the symmetries and inversion" % len(W))
        pairs = [divmod(int(k), len(X)) for k in np.unique(w.astype(np.int64) * len(X) + x)]
        assert all((W[i] + X[j]) % 2 == 0 for i, j in pairs)
        low2 = min(W[i] - abs(X[j]) for i, j in pairs)          # 2 min W_d(sigma, +-1)
        print("  with the wing sign       min W_d/(F/2) lower by the factor 1 - %.3g;  max |X_d|/W_d = %.3g"
              % (Fraction(low - low2, low), max(Fraction(abs(X[j]), W[i]) for i, j in pairs)))
        ratio = np.array([float(Fraction(v, F)) for v in W])[w]
        np.save(os.path.join(work, "W_%s_%d.npy" % (metric, d)), ratio)
        if (metric, d) in (("BTM", 29), ("SSTM", 32)):
            print("  distance, states, range of W_d/F, states with W_d < F")
            for k in range(12):
                r = ratio[dist == k]
                print("    %2d %9d  %10.4f %10.4f  %8d" % (k, len(r), r.min(), r.max(), (r < 1).sum()))
    if metric == "BTM":
        print("\nevenness of the corner partition (floating point)\n   d        R_d      1/R_d    rho_d   min W_d/F   deviation")
        A = cube.corner_coefficients(metric)
        for d, W in cube.words_by_state(T, (0, 0), A, (28, 29, 30, 31, 40, 60)).items():
            R = float(Fraction(cube.total_words(metric, d), N))
            print("  %2d %10.4g %10.4g   %.5f  %10.4g   %.4f" % (d, R, 1 / R, W.min() / F / R, W.min() / F, W.std() / W.mean()))


if __name__ == "__main__":
    main(sys.argv[1], sys.argv[2])
