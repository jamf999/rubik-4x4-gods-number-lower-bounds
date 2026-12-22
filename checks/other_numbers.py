"""The remaining numbers of the paper that come from small computations.

usage: python3 other_numbers.py WORKDIR        (after corner_counts.py for the three metrics)
"""
import itertools
import os
import sys
from fractions import Fraction
from math import exp, factorial, log

import numpy as np

import cube
from cube import INDEX, N, PLACES

MOVE = [[np.array([INDEX[cube.turn(p, a, l)] for p in PLACES]) for l in (1, 2, 3)] for a in range(3)]
KIND = [cube.kind(p) for p in PLACES]
CENTRES = [i for i in range(96) if KIND[i] == "centre"]
REFERENCE = [INDEX[cube.STICKERS[c][0]] for c in cube.FREE]
CORNER_PLACES = [INDEX[p] for c in cube.FREE for p in cube.STICKERS[c]]


def orbit(points, moves):
    seen, todo = {points}, [points]
    for x in todo:
        for f in moves:
            y = tuple(int(f[i]) for i in x)
            if y not in seen:
                seen.add(y)
                todo.append(y)
    return seen


WINGS = sorted(x for x, in orbit((KIND.index("wing"),), sum(MOVE, [])))         # one sticker of every wing


def heading(text):
    print("\n" + text)


# ---------------------------------------------------------------- Lemma 2.2
def commutators():
    heading("Lemma 2.2: two commutators and 2-transitivity")
    r = lambda a, l: MOVE[a][l - 1]
    inverse = lambda f: np.argsort(f)
    support = lambda f: {i for i in range(96) if f[i] != i}
    for y in (r(0, 1)[r(1, 1)[inverse(r(0, 1))]], r(0, 3)[r(1, 1)[inverse(r(0, 3))]]):
        z = r(1, 3)
        c = y[z[inverse(y)[inverse(z)]]]
        moved = support(c)
        assert (c[c[c]] == np.arange(96)).all()
        print("  common points", [PLACES[i] for i in sorted(support(y) & support(z))], " the commutator moves", len(moved), {KIND[i] for i in moved}, "places and has order 3")
    for name, x in (("centres", CENTRES), ("wings", WINGS)):
        print("  ordered pairs of", name, "in one orbit:", len(orbit((x[0], x[1]), sum(MOVE, []))) == 24 * 23)


# ---------------------------------------------------------------- Tables 3 and 4, Sections 4.4 and 6.3
def plain(work):
    heading("Tables 3 and 4; mean number of syllables (Section 4.4); signs of the wing permutation (Section 6.3)")
    for metric in cube.METRICS:
        a, A, b = cube.axis_polynomial(metric), cube.corner_coefficients(metric), cube.corner_coefficients(metric, True)
        first = cube.DEPTHS[metric][0]
        d = {"BTM": 29, "SSTM": 32, "OBTM": 34}[metric]
        print("  %s: A = %s, lambda = %.4f, A_qc = %s" % (metric, a[1:], cube.growth_rate(a), [row[1:] for row in A]))
        print("     R_d:", ", ".join("%d: %.5g" % (k, Fraction(cube.total_words(metric, k), N)) for k in range(first, first + 4)))

        def mean(marked):                                   # derivative of the generating function at 1
            e, g = [0] * (d + 1), [0] * (d + 1)
            for m in range(1, d + 1):
                e[m] = (a[m] if m <= 3 else 0) + 2 * sum(a[c] * e[m - c] for c in (1, 2, 3) if m > c)
                g[m] = (marked[m] if m <= 3 else 0) + 2 * sum(a[c] * g[m - c] + marked[c] * e[m - c] for c in (1, 2, 3) if m > c)
            return Fraction(3 * sum(g), 1 + 3 * sum(e))
        print("     words of cost <= %d: %.2f syllables on average, %.2f of them move corners" % (d, mean(a), mean([x - y for x, y in zip(a, A[0])])))
        beta = [sum(abs(b[q][c]) for q in range(4)) for c in range(4)]
        d = cube.DEPTHS[metric][-1]
        low = np.load(os.path.join(work, "W_%s_%d.npy" % (metric, d))).min()
        y = Fraction(cube.series(beta, d), cube.F)
        print("     beta = %s, growth rate %.2f, Y_%d / min W_%d = %.3g, (min W - Y)/F = %.4f" % (beta[1:], cube.growth_rate(beta), d, d, float(y) / low, low - float(y)))


# ---------------------------------------------------------------- small permutation modules
def syllables(metric, points):
    """for each axis the pairs (cost, permutation of the numbers of the given points) of the syllables v != 1"""
    number = {p: i for i, p in enumerate(points)}
    out = []
    for a in range(3):
        g = [np.array([number[int(f[p])] for p in points]) for f in MOVE[a]]
        rows = []
        for v, c in cube.syllable_costs(metric).items():
            f = np.arange(len(points))
            for l in range(3):
                for _ in range(v[l]):
                    f = g[l][f]
            if c:
                rows.append((c, f))
        out.append(rows)
    return out


def evolve(syl, start, depths):
    """W_d for all columns of `start`: rows are states, a new syllable is put in front of the word"""
    P = [[start] * 3, [0 * start] * 3, [0 * start] * 3]
    W, out = start, {}
    back = [[(c, np.argsort(f)) for c, f in s] for s in syl]
    for m in range(1, max(depths) + 1):
        E = [sum(P[c - 1][a][f] for c, f in back[a]) for a in range(3)]
        W = W + E[0] + E[1] + E[2]
        P = [[E[1] + E[2], E[0] + E[2], E[0] + E[1]], P[0], P[1]]
        if m in depths:
            out[m] = W
    return out


def growth():
    heading("Section 6.5: growth rates in BTM (absolute values)")
    for name, points in (("place of one centre", CENTRES), ("place of one wing", WINGS), ("place and twist of one corner", CORNER_PLACES)):
        n, syl = len(points), syllables("BTM", points)
        step = [np.zeros((3 * n, 3 * n)) for _ in range(4)]     # states (axis of the last syllable, place)
        for a in range(3):
            for b in range(3):
                if a != b:
                    for c, f in syl[a]:
                        step[c][a * n + f, b * n + np.arange(n)] += 1
        one, zero = np.eye(3 * n), np.zeros((3 * n, 3 * n))
        e = np.linalg.eigvals(np.block([step[1:], [one, zero, zero], [zero, one, zero]]))
        print("  %-32s %s" % (name, " ".join("%.3f" % x for x in sorted(abs(e), reverse=True)[:3])))
    T = [y for y, _ in cube.corner_tables()]                    # the places of all corners: decay of the deviation from the mean
    W = cube.words_by_state(T, 0, cube.corner_coefficients("BTM"), (100, 101, 120, 121, 140, 141))
    dev = {d: np.sqrt(((w / w.mean() - 1)**2).mean()) * w.mean() for d, w in W.items()}
    print("  %-32s %s" % ("places of all corners", " ".join("%.3f" % (dev[d + 1] / dev[d]) for d in (100, 120, 140))), "(from the deviations at d = 100, 120, 140)")


def centre_colour():
    heading("Section 6.5: colour at one centre place in BTM")
    faces = [[i for i, p in enumerate(CENTRES) if cube.face(PLACES[p]) == (a, x)] for a in range(3) for x in (0, 5)]
    start = np.zeros((24, 6))
    for k, f in enumerate(faces):
        start[f, k] = 1
    for d, w in evolve(syllables("BTM", CENTRES), start, (20, 30)).items():
        w = w / w.mean()
        print("  d=%d: the least frequent colour is lower than the average by %.2g, the most frequent higher by %.2g" % (d, 1 - w.min(), w.max() - 1))


# ---------------------------------------------------------------- Computation 7.4
def squares():
    heading("Computation 7.4: smallest value of ratio_d(g^2) in BTM")
    faces = [[p for p in CENTRES if cube.face(PLACES[p]) == (a, x)] for a in range(3) for x in (0, 5)]
    groups = {"corners": (CORNER_PLACES, [[r] for r in REFERENCE]), "wings": (WINGS, [[w] for w in WINGS]), "centres": (CENTRES, faces)}
    names = list(groups)                                        # an event is (starting set, place): some point of the set is at the place
    size = {k: len(p) * len(s) for k, (p, s) in groups.items()}
    offset = dict(zip(names, np.cumsum([1] + [size[k] for k in names])))
    total = 1 + sum(size.values())
    A = {d: np.zeros((total, total)) for d in (29, 30)}
    for x, y in itertools.combinations_with_replacement(names, 2):
        (p, s), (q, t) = groups[x], groups[y]
        start = np.zeros((len(p) * len(q), len(s) * len(t)))
        for i, u in enumerate(s):
            for j, v in enumerate(t):
                for g in u:
                    for h in v:
                        start[p.index(g) * len(q) + q.index(h), i * len(t) + j] = 1
        syl = [[(c, (f[:, None] * len(q) + g[None, :]).ravel()) for (c, f), (_, g) in zip(k, l)] for k, l in zip(syllables("BTM", p), syllables("BTM", q))]
        for d, w in evolve(syl, start, (29, 30)).items():       # w[(place, place'), (set, set')]
            w = w.reshape(len(p), len(q), len(s), len(t)).transpose(2, 0, 3, 1).reshape(size[x], size[y])
            A[d][offset[x]:offset[x] + size[x], offset[y]:offset[y] + size[y]] = w
            A[d][offset[y]:offset[y] + size[y], offset[x]:offset[x] + size[x]] = w.T
    B = np.zeros((total, total))                                # the same for one word per position
    marginal = np.concatenate([[1.0], np.full(size["corners"], 1 / 21), np.full(size["wings"], 1 / 24), np.full(size["centres"], 1 / 6)])
    B[:] = np.outer(marginal, marginal)

    def block(name, f):
        p, s = groups[name]
        o = offset[name]
        for (i, a), (j, b) in itertools.product(itertools.product(range(len(s)), range(len(p))), repeat=2):
            B[o + i * len(p) + a, o + j * len(p) + b] = f(i, a, j, b)
    block("corners", lambda i, a, j, b: (a == b) / 21 if i == j else (a // 3 != b // 3) / (21 * 18))
    block("wings", lambda i, a, j, b: (a == b) / 24 if i == j else (a != b) / (24 * 23))
    block("centres", lambda i, a, j, b: ((a == b) / 6 if a == b or i != j else 3 / (6 * 23)) if i == j else (a != b) * 4 / (6 * 23))
    for d in (29, 30):
        T_d = cube.total_words("BTM", d)
        A[d][0, 0] = T_d
        for k in names:                                         # one event alone: sum over the places of another piece
            p, s = groups[k]
            o, n = offset[k], size[k]
            single = np.diag(A[d])[o:o + n]
            A[d][0, o:o + n] = A[d][o:o + n, 0] = single
        A[d] /= N
    print("  functions: %d, dimension of the space: %d" % (total, (np.linalg.eigvalsh(B) > 1e-9).sum()))
    everything = np.arange(total)
    for name, part in [("all", everything)] + [(k, np.r_[0, offset[k]:offset[k] + size[k]]) for k in names]:
        e, V = np.linalg.eigh(B[np.ix_(part, part)])
        Q = V[:, e > 1e-9] / np.sqrt(e[e > 1e-9])
        print("  %-8s dimension %3d " % (name, Q.shape[1]), " ".join("d=%d: %.3f" % (d, np.linalg.eigvalsh(Q.T @ A[d][np.ix_(part, part)] @ Q)[0]) for d in (29, 30)))


# ---------------------------------------------------------------- Section 9
def estimates():
    heading("Section 9: estimates")
    for metric in cube.METRICS:
        for d in range(cube.DEPTHS[metric][-1], cube.DEPTHS[metric][-1] + 3):
            R = float(Fraction(cube.total_words(metric, d), N))
            print("  %s d=%d: log10 of N exp(-R_d) = %.1f" % (metric, d, (log(N) - R) / log(10)))
    print("  words of cost <= 15 in BTM: %.2g" % cube.total_words("BTM", 15))
    # 3x3x3: 18 face turns, opposite faces commute; 2x2x2: 9 turns of three faces
    for name, a, n in (("3x3x3", [0, 6, 9, 0], factorial(8) * 3**7 * factorial(12) * 2**11 // 2), ("2x2x2", [0, 3, 0, 0], cube.NC)):
        ratio = lambda d: Fraction(cube.series(a, d), n)
        plain = next(d for d in itertools.count(1) if ratio(d) >= 1)
        guess = next(d for d in itertools.count(1) if log(n) - float(ratio(d)) < 0)
        print("  %s: %d positions, the plain count proves %d, the estimate gives %d" % (name, n, plain, guess))
    print("  positions of the 4x4x4 cube per position of the 3x3x3 cube: %.3g" % (N / (factorial(8) * 3**7 * factorial(12) * 2**10)))


if __name__ == "__main__":
    commutators()
    plain(sys.argv[1])
    growth()
    centre_colour()
    squares()
    estimates()
