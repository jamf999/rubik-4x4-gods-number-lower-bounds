"""Model of the 4x4x4 cube and the counting recurrence, shared by the programs in this folder.

The notation is that of the paper.  The places are the 96 points of {0,...,5}^3 with exactly one
coordinate in {0,5}; r_{a,l} is the quarter turn of the layer l along the axis a; the corner in the
layers (0,0,0) is held fixed; and v = (v(1),v(2),v(3)) stands for r_{a,1}^v(1) r_{a,2}^v(2) r_{a,3}^v(3).
"""
import itertools
from math import factorial

import numpy as np

METRICS = ("BTM", "SSTM", "OBTM")
DEPTHS = {"BTM": (28, 29, 30), "SSTM": (31, 32, 33), "OBTM": (34, 35)}
NC = factorial(7) * 3**6                    # corner states
F = factorial(24)**2 // factorial(4)**6     # positions over one corner state
N = NC * F                                  # positions

# ---------------------------------------------------------------- places, layers, turns
PLACES = [p for p in itertools.product(range(6), repeat=3) if sum(x in (0, 5) for x in p) == 1]
INDEX = {p: i for i, p in enumerate(PLACES)}


def layer(p, a):
    return min(max(p[a], 1), 4) - 1


def rotate(p, a):
    """quarter turn of the whole cube about the axis a"""
    b, c = (a + 1) % 3, (a + 2) % 3
    q = list(p)
    q[b], q[c] = 5 - p[c], p[b]
    return tuple(q)


def turn(p, a, l):
    """quarter turn r_{a,l} of one layer"""
    return rotate(p, a) if layer(p, a) == l else p


def piece(p):
    """the piece that has a sticker at the place p, given by its three layers"""
    return tuple(layer(p, a) for a in range(3))


def kind(p):
    return {3: "corner", 2: "wing", 1: "centre"}[sum(l in (0, 3) for l in piece(p))]


def face(p):
    return next((a, p[a]) for a in range(3) if p[a] in (0, 5))


# ---------------------------------------------------------------- syllables and plain counts
def syllable_costs(metric):
    """cost of every (v(1),v(2),v(3)) in (Z/4)^3: distance from 0, with moves taken modulo whole-cube rotations"""
    allowed = {"BTM": lambda i, j: True, "SSTM": lambda i, j: i == j, "OBTM": lambda i, j: i == 0 or j == 3}[metric]
    moves = set()
    for i in range(4):
        for j in range(i, 4):
            if allowed(i, j) and (i, j) != (0, 3):
                for t in (1, 2, 3):
                    v = [t if i <= l <= j else 0 for l in range(4)]
                    moves.add(tuple((v[l] - v[0]) % 4 for l in (1, 2, 3)))
    cost, frontier = {(0, 0, 0): 0}, [(0, 0, 0)]
    while frontier:
        new = []
        for v in frontier:
            for g in moves:
                w = tuple((x + y) % 4 for x, y in zip(v, g))
                if w not in cost:
                    cost[w] = cost[v] + 1
                    new.append(w)
        frontier = new
    assert len(cost) == 64
    return cost


def corner_coefficients(metric, signed=False):
    """A[q][c]: number of syllables v != 1 with v(3) = q and cost c.
    With signed=True every syllable is counted with the sign of its permutation of the wings."""
    A = [[0] * 4 for _ in range(4)]
    for v, c in syllable_costs(metric).items():
        if c:
            A[v[2]][c] += (-1)**(v[0] + v[1]) if signed else 1
    return A


def series(a, d):
    """sum of the coefficients up to x^d of 1 + 3a/(1-2a), where a = [0, a1, a2, a3]"""
    e = [0] * (d + 1)
    for m in range(1, d + 1):
        e[m] = (a[m] if m <= 3 else 0) + 2 * sum(a[c] * e[m - c] for c in (1, 2, 3) if m - c >= 1)
    return 1 + 3 * sum(e)


def axis_polynomial(metric):
    A = corner_coefficients(metric)
    return [sum(A[q][c] for q in range(4)) for c in range(4)]


def total_words(metric, d):
    """T_d"""
    return series(axis_polynomial(metric), d)


def growth_rate(a):
    """1/x for the positive root x of 2 a(x) = 1"""
    lo, hi = 1e-6, 1.0
    for _ in range(200):
        x = (lo + hi) / 2
        lo, hi = (x, hi) if 2 * (a[1] * x + a[2] * x**2 + a[3] * x**3) < 1 else (lo, x)
    return 1 / lo


# ---------------------------------------------------------------- corner states
CORNERS = sorted({piece(p) for p in PLACES if kind(p) == "corner"})
FREE = CORNERS[1:]                          # CORNERS[0] = (0,0,0) is held fixed


def corner_places(c):
    """the three places of a corner in cyclic order (same sense for all corners); the first one, on a face
    orthogonal to the axis 0, is the reference place"""
    s = {face(p)[0]: p for p in PLACES if piece(p) == c}
    even = sum(l == 0 for l in c) % 2 == 0
    return [s[a] for a in ((0, 1, 2) if even else (0, 2, 1))]


STICKERS = {c: corner_places(c) for c in CORNERS}
WHERE = {p: (c, t) for c in CORNERS for t, p in enumerate(STICKERS[c])}
PERMS = np.array(list(itertools.permutations(range(7))))
TWISTS = np.array([[c // 3**i % 3 for i in range(6)] for c in range(729)])
TWISTS = np.hstack([TWISTS, (-TWISTS.sum(1) % 3)[:, None]])     # the seventh twist makes the sum 0


def twist_code(t):
    return (t[..., :6] % 3 * 3**np.arange(6)).sum(-1)


def corner_turn(a):
    """gamma_a: the piece at FREE[i] goes to FREE[to[i]] and is twisted by tw[i] relative to the reference places"""
    to, tw = np.arange(7), np.zeros(7, int)
    for i, c in enumerate(FREE):
        images = [WHERE[turn(p, a, 3)] for p in STICKERS[c]]
        d, t = images[0]
        assert [x for x in images] == [(d, (t + k) % 3) for k in range(3)]
        to[i], tw[i] = FREE.index(d), t
    assert tw.sum() % 3 == 0
    return to, tw


def corner_tables():
    """gamma_a acting on the corner states from the right.  A corner state sigma is the list (y_i, t_i): it moves the
    reference sticker of the i-th corner to the corner y_i, twisted by t_i.  The states form an array of 5040 rows
    (the lists y) and 729 columns (the codes of t), and sigma gamma_a is found by a permutation of the rows and one
    of the columns; T[a] is this pair of permutations."""
    rank = np.zeros((7,) * 7, np.int64)
    rank[tuple(PERMS.T)] = np.arange(5040)
    T = []
    for a in range(3):
        to, tw = corner_turn(a)
        T.append((rank[tuple(PERMS[:, to].T)], twist_code(TWISTS[:, to] + tw)))
    return T


# ---------------------------------------------------------------- the recurrence (4.1)
def words_by_state(T, start, A, depths, dtype=np.float64, mod=None):
    """Evaluate the recurrence (4.1) on a finite set of states and return {d: W_d}.

    T[a] is the permutation s -> s gamma_a, as an index array or, if the states form a rectangular array, as a pair of
    index arrays for the rows and the columns; `start` is the state of the empty word, and A[q][c] the number of
    syllables that act as gamma_a^q and have cost c.  dtype=float gives floating point, dtype=object exact integers,
    and dtype=np.int64 with a modulus below 2^31 exact residues."""
    pairs = [t if isinstance(t, tuple) else (t, np.zeros(1, int)) for t in T]
    back = [[None] + [tuple(f(t) for t in ts) for f in (lambda t: t[t][t], lambda t: t[t], lambda t: t)] for ts in pairs]
    rows, columns = len(pairs[0][0]), len(pairs[0][1])
    blocks = [slice(i, i + max(1, 40000 // columns)) for i in range(0, rows, max(1, 40000 // columns))]
    new = lambda: np.zeros((rows, columns), dtype)
    P = [[new() for _ in range(3)] for _ in range(3)]       # P[c-1][a] = P_{m-c,a}
    E, W, out = [new() for _ in range(3)], new(), {}
    for z in P[0] + [W]:
        z[start] = 1
    for m in range(1, max(depths) + 1):
        for a in range(3):                                  # E_{m,a}(s) = sum_{q,c} A[q][c] P_{m-c,a}(s gamma_a^-q)
            for B in blocks:
                e = 0
                for q in range(4):
                    r, k = (B, slice(None)) if q == 0 else (back[a][q][0][B], back[a][q][1])
                    terms = [A[q][c] * P[c - 1][a][r] for c in (1, 2, 3) if A[q][c]]
                    if terms:
                        e = e + sum(terms[1:], terms[0])[:, k]
                E[a][B] = e % mod if mod else e
        P = [P[2], P[0], P[1]]
        for B in blocks:
            s = E[0][B] + E[1][B] + E[2][B]
            W[B] = (W[B] + s) % mod if mod else W[B] + s
            for a in range(3):                              # P_{m,a} = sum of E_{m,b} over b != a
                P[0][a][B] = s - E[a][B]
        if m in depths:
            out[m] = W.copy() if isinstance(T[0], tuple) else W[:, 0].copy()
    return out
