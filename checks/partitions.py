"""Partitions that involve wings and centres: Tables 10 and 11 (floating point, relative error below 2e-4).

usage: python3 partitions.py METRIC PART WORKDIR

PART is  test    all words of cost <= 4 are applied to the cube and compared with the recurrence for the corner states,
                 without and with the wing sign, and all words of cost <= 3 with the C programs;
         one     the corner state and one further piece (Table 10), for one wing and one colour or, with the further
                 option --all, for all of them;
         wings, mixed, colour, large     the rows of Table 11 that involve wings or centres.
The output shows the smallest ratio of words to positions, for the best and for the worst choice of the pieces.
The C programs product.c and one_piece.c are compiled into WORKDIR.
"""
import itertools
import os
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction
from math import log

import numpy as np

import cube
from cube import INDEX, N, NC, PLACES

DEPTH = {"BTM": 30, "SSTM": 33, "OBTM": 35}
CORES = os.cpu_count()

# ---------------------------------------------------------------- the points: 96 places and the 8 corners as wholes
CORNER_POINT = {c: 96 + i for i, c in enumerate(cube.CORNERS)}
MOVE = [[np.array([INDEX[cube.turn(p, a, l)] for p in PLACES]
                  + [CORNER_POINT[cube.piece(cube.turn(cube.STICKERS[c][0], a, l))] for c in cube.CORNERS]) for l in (1, 2, 3)] for a in range(3)]


def orbit(point):
    seen, todo = {point}, [point]
    for x in todo:
        for t in itertools.chain(*MOVE):
            if int(t[x]) not in seen:
                seen.add(int(t[x]))
                todo.append(int(t[x]))
    return sorted(seen)


# a wing is represented by its sticker in the class w; the wings are ordered by the distance from the fixed corner
WINGS = sorted(orbit(next(INDEX[p] for p in PLACES if cube.kind(p) == "wing")), key=lambda i: (sum(cube.piece(PLACES[i])), cube.piece(PLACES[i])))
CENTRES = [INDEX[p] for p in PLACES if cube.kind(p) == "centre"]
COLOURS = [[INDEX[p] for p in PLACES if cube.kind(p) == "centre" and cube.face(p) == (a, x)] for a in range(3) for x in (0, 5)]
REFERENCE = [INDEX[cube.STICKERS[c][0]] for c in cube.FREE]
assert len(WINGS) == len(CENTRES) == 24
PARALLEL = [i for i in WINGS if cube.piece(PLACES[i])[0] in (1, 2)]           # the eight wings on the edges parallel to the axis 0

# ---------------------------------------------------------------- the number of a corner state, as in cube.corner_tables()
RANK = np.zeros((7,) * 7, np.int64)
RANK[tuple(cube.PERMS.T)] = np.arange(5040)
STICKER = np.zeros((2, 104), np.int64)                      # corner and twist of the places of the seven free corners
for p, (c, t) in cube.WHERE.items():
    if c in cube.FREE:
        STICKER[:, INDEX[p]] = cube.FREE.index(c), t


def state_number(maps):
    y, t = STICKER[:, maps[:, REFERENCE]]
    return RANK[tuple(y.T)] * 729 + cube.twist_code(t)


class Tuple:
    """the places of several points of one orbit, in order"""
    def __init__(self, points):
        self.points = list(points)
        self.all = orbit(self.points[0])
        self.local = np.full(104, -1)
        self.local[self.all] = np.arange(len(self.all))
        self.weights = len(self.all)**np.arange(len(self.points))
        code = self.local[self.points] @ self.weights
        seen = np.zeros(len(self.all)**len(self.points), bool)
        seen[code] = True
        frontier = np.array([code])
        while len(frontier):
            digits = [frontier // w % len(self.all) for w in self.weights]
            new = np.concatenate([self.move(digits, t) for t in itertools.chain(*MOVE)])
            frontier = np.unique(new[~seen[new]])
            seen[frontier] = True
        codes = np.flatnonzero(seen)
        self.size, self.digits = len(codes), [codes // w % len(self.all) for w in self.weights]
        self.number = np.full(len(seen), -1, np.int32)
        self.number[codes] = np.arange(self.size)
        self.start = [int(self.number[code])]

    def __len__(self):
        return self.size

    def move(self, digits, t):
        image = self.local[t[self.all]]
        return sum(image[d] * w for d, w in zip(digits, self.weights))

    def table(self, a, l):
        return self.number[self.move(self.digits, MOVE[a][l])]

    def classes(self, maps):
        """classes of the images under the given maps, which are rows of 104 points"""
        return [self.number[self.local[maps[:, self.points]] @ self.weights]]


class Set:
    """the set of the places of several wings, or of several centres"""
    def __init__(self, points):
        self.points = points
        self.all = sorted(WINGS) if points[0] in WINGS else CENTRES
        bit = np.zeros(104, np.int64)
        bit[self.all] = 1 << np.arange(24)
        self.bit = bit
        self.codes = np.sort([sum(1 << i for i in c) for c in itertools.combinations(range(24), len(points))])
        self.start = [int(np.searchsorted(self.codes, bit[points].sum()))]

    def __len__(self):
        return len(self.codes)

    def table(self, a, l):
        image = self.bit[MOVE[a][l][self.all]]
        return np.searchsorted(self.codes, sum((self.codes >> i & 1) * image[i] for i in range(24)))

    def classes(self, maps):
        return [np.searchsorted(self.codes, self.bit[maps[:, self.points]].sum(1))]


class Place(Tuple):
    """the place of one point that is known only to belong to a given set (a centre of a given colour)"""
    def __init__(self, points):
        super().__init__(points[:1])
        self.points, self.start = points, self.number[self.local[points]].tolist()

    def classes(self, maps):
        return [self.number[self.local[maps[:, p]]] for p in self.points]


class CornerState:
    """the corner state sigma, numbered by the index of sigma^-1, so that a turn in front of the word acts by cube.corner_tables()"""
    start = [0]

    def __len__(self):
        return NC

    def table(self, a, l):
        y, t = cube.corner_tables()[a]
        return np.argsort((y[:, None] * 729 + t).ravel()) if l == 2 else np.arange(NC)

    def classes(self, maps):
        return [state_number(np.argsort(maps[:, :96], 1))]


class One:
    """the trivial partition"""
    start = [0]
    __len__ = lambda self: 1
    table = lambda self, a, l: np.zeros(1, int)
    classes = lambda self, maps: [np.zeros(len(maps), int)]


# ---------------------------------------------------------------- calls of the C programs
def costs(metric):
    c = cube.syllable_costs(metric)
    return [c[u & 3, u >> 2 & 3, u >> 4] for u in range(64)]


COUNTER = itertools.count()


def count(work, metric, x, y, threads, depth=None, dump=None):
    """[(d, classes, smallest ratio of words to positions, average ratio)] for the last two depths"""
    path = os.path.join(work, "table_%d_%d.bin" % (os.getpid(), next(COUNTER)))
    piece = isinstance(x, CornerState) and len(y) == 24
    with open(path, "wb") as f:
        write = lambda data: np.asarray(data, np.int32).tofile(f)
        if piece:                                           # one_piece.c
            write([NC, len(y.start)] + y.start + costs(metric))
            write([[cube.layer(PLACES[i], a) for i in y.all] for a in range(3)])
            rotation = [np.array([INDEX[cube.rotate(p, a)] for p in PLACES]) for a in range(3)]
            write([y.local[r[y.all]] for r in rotation])
            for a in range(3):
                g = x.table(a, 2)
                s = np.arange(NC)
                s = s[(s < g) & (s < g[g]) & (s < g[g[g]])]
                write(np.stack([s, g[s], g[g[s]], g[g[g[s]]]], 1))
        else:                                               # product.c
            write([len(x), len(y), x.start[0], len(y.start)] + y.start + costs(metric))
            for z in (x, y):
                for a in range(3):
                    for l in range(3):
                        write(z.table(a, l))
    try:
        out = subprocess.run([os.path.join(work, "one_piece" if piece else "product"), path, str(threads), str(depth or DEPTH[metric])] + ([dump] if dump else []),
                             check=True, capture_output=True, text=True).stdout
    finally:
        os.remove(path)
    rows = [line.split() for line in out.splitlines()]
    result = [(int(d), int(n), float(low), float(mean)) for d, n, low, mean in rows]
    for d, _, _, mean in result:
        assert abs(mean / float(Fraction(cube.total_words(metric, d), N)) - 1) < 2e-4
    return result


# ---------------------------------------------------------------- brute force
def all_words(metric, depth):
    """{(cost, axis of the first syllable): the maps of these words on the 104 points}"""
    words = {(0, None): np.arange(104, dtype=np.uint8)[None]}
    syllables = [[], [], []]
    for a in range(3):
        for v, c in cube.syllable_costs(metric).items():
            f = words[0, None][0]
            for l in range(3):
                for _ in range(v[l]):
                    f = MOVE[a][l].astype(np.uint8)[f]
            if c:
                syllables[a].append((c, f))
    for m in range(1, depth + 1):                           # a syllable is put in front of a shorter word
        for a in range(3):
            words[m, a] = np.concatenate([f[g] for c, f in syllables[a] for (k, b), g in words.items() if k + c == m and b != a])
    return words


def test_recurrence(metric, words):
    """the recurrence of corner_counts.py, without and with the sign of the permutation of the wings"""
    p = 2**31 - 1
    plain, signed = np.zeros(NC, np.int64), np.zeros(NC, np.int64)
    number = np.zeros(104, np.int8)
    number[WINGS] = np.arange(24)
    for maps in np.array_split(words, 1 + len(words) // 200000):
        state, wing = state_number(maps), number[maps[:, WINGS]]
        odd = sum((wing[:, i:i + 1] > wing[:, i + 1:]).sum(1) for i in range(23)) % 2
        plain += np.bincount(state, minlength=NC)
        signed += np.bincount(state[odd == 0], minlength=NC) - np.bincount(state[odd == 1], minlength=NC)
    for got, sign in ((plain, False), (signed, True)):
        want = cube.words_by_state(cube.corner_tables(), (0, 0), cube.corner_coefficients(metric, sign), (4,), np.int64, p)[4].ravel()
        assert (got % p == want).all()
    print("  %-40s %8d classes, %6d of them hit: all counts agree, also with the wing sign" % ("corner state, cost <= 4", NC, (plain > 0).sum()), flush=True)


def test(work, metric):
    words = all_words(metric, 4)
    total = [sum(len(g) for (m, _), g in words.items() if m <= d) for d in (3, 4)]
    assert total == [cube.total_words(metric, d) for d in (3, 4)]
    print("%s: %d words of cost <= 3 and %d words of cost <= 4" % (metric, *total))
    test_recurrence(metric, np.concatenate(list(words.values())))
    words = np.concatenate([g for (m, _), g in words.items() if m <= 3])
    corner, sticker = CornerState(), lambda k: Tuple(REFERENCE[:k])
    cases = [("corner state x wing 3", corner, Tuple(WINGS[3:4])), ("corner state x wing 11", corner, Tuple(WINGS[11:12])),
             ("corner state x place of the colour 0", corner, Place(COLOURS[0])), ("corner state x place of the colour 1", corner, Place(COLOURS[1])),
             ("3 corners x 2 wings", sticker(3), Tuple([WINGS[0], WINGS[4]])), ("places of all corners x 2 wings", Tuple(range(97, 104)), Tuple([WINGS[3], WINGS[4]])),
             ("2 wings x one colour", Tuple([WINGS[0], WINGS[3]]), Set(COLOURS[3])), ("8 wings as a set", Set(PARALLEL), One()), ("3 wings", Tuple([WINGS[i] for i in (0, 3, 13)]), One())]
    dump = os.path.join(work, "dump_%s.bin" % metric)
    for name, x, y in cases:
        count(work, metric, x, y, CORES, 3, dump)
        got = np.fromfile(dump)
        want = np.zeros(len(x) * len(y), np.int64)
        for i in y.classes(words):
            want += np.bincount(x.classes(words)[0] * len(y) + i, minlength=len(want))
        assert (np.rint(got) == want).all() and abs(got - want).max() < 1e-3 * want.max()
        print("  %-40s %8d classes, %6d of them hit: all counts agree" % (name, len(want), (want > 0).sum()), flush=True)
    os.remove(dump)


# ---------------------------------------------------------------- the tables
def representatives(choices, key):
    """one choice from each class under the six symmetries of the cube that fix the corner (0,0,0)"""
    acts = []
    for s in itertools.permutations(range(3)):
        f = np.array([INDEX[tuple(p[i] for i in s)] for p in PLACES])
        wing = {cube.piece(PLACES[i]): i for i in WINGS}        # a reflection may move the other sticker of a wing to the class w
        acts.append({i: wing[cube.piece(PLACES[f[i]])] if i in wing.values() else int(f[i]) for i in range(96)})
    seen, out = set(), []
    for c in choices:
        if key(c) not in seen:
            out.append(c)
            seen |= {key([[g[i] for i in part] for part in c]) for g in acts}
    return out


def show(name, metric, results):
    R = float(Fraction(cube.total_words(metric, DEPTH[metric]), N))
    r, worst = min(x[-1][2] for x in results), max(x[-1][2] for x in results)
    print("  %-48s %9d classes  %3d choices  smallest ratio %.4f .. %.4f  rho %.4f  -ln rho %.4f" % (name, results[0][-1][1], len(results), r, worst, r / R, -log(r / R)), flush=True)


def one(work, metric):
    for name, choices in (("corner state and place of one wing", [Tuple([w]) for w in WINGS]), ("corner state and colour at one centre place", [Place(c) for c in COLOURS])):
        rs = [count(work, metric, CornerState(), y, CORES) for y in (choices if "--all" in sys.argv else choices[:1])]
        print("  %-45s %9d classes" % (name, NC * 24 // len(choices[0].start)), "  ".join("d=%d: %.5f .. %.5f" % (rs[0][i][0], min(r[i][2] for r in rs), max(r[i][2] for r in rs)) for i in (0, 1)), flush=True)


NEAR = WINGS[:6]                                            # the wings on the three edges at the fixed corner


def unordered(choice):
    return tuple(tuple(sorted(part)) for part in choice)


def wings(work, metric):
    single = lambda points: count(work, metric, Tuple(points), One(), 1)
    with ThreadPoolExecutor(CORES) as pool:                 # many small jobs at the same time
        for k in (1, 2, 3):
            cs = representatives([[c] for c in itertools.combinations(WINGS, k)], unordered)
            show("place of 1 wing" if k == 1 else "places of %d wings" % k, metric, list(pool.map(lambda c: single(c[0]), cs)))
        show("places of one centre colour", metric, list(pool.map(lambda c: count(work, metric, Set(c), One(), 1), COLOURS)))
        cs = representatives([[c] for c in itertools.combinations(NEAR, 4)], unordered)
        show("places of 4 wings", metric, list(pool.map(lambda c: single(c[0]), cs)))
    show("places of two opposite centre colours, together", metric, [count(work, metric, Set(COLOURS[0] + COLOURS[1]), One(), CORES)])
    show("places of 8 wings on parallel edges, together", metric, [count(work, metric, Set(PARALLEL), One(), CORES)])
    cs = representatives([[c] for c in itertools.combinations(NEAR, 5)], unordered)
    show("places of 5 wings", metric, [count(work, metric, Tuple(c[0]), One(), CORES) for c in cs])


def mixed(work, metric):
    pairs = representatives([[c] for c in itertools.combinations(NEAR, 2)], unordered)
    show("places of all corners and of 2 wings", metric, [count(work, metric, Tuple(range(97, 104)), Tuple(c[0]), CORES) for c in pairs])
    show("3 corners with twist and places of 2 wings", metric, [count(work, metric, Tuple(REFERENCE[:3]), Tuple(c[0]), CORES) for c in pairs])
    show("4 corners with twist and place of 1 wing", metric, [count(work, metric, Tuple(REFERENCE[:4]), Tuple([w]), CORES) for w in (WINGS[0], WINGS[3])])


def colour(work, metric):
    cs = representatives([[c, tuple(k)] for c in itertools.combinations(NEAR, 2) for k in COLOURS], unordered)
    show("places of 2 wings and of one centre colour", metric, [count(work, metric, Tuple(c), Set(list(k)), CORES) for c, k in cs])


def large(work, metric):
    show("places of all corners and of one centre colour", metric, [count(work, metric, Tuple(range(97, 104)), Set(c), CORES) for c in COLOURS[:2]])


if __name__ == "__main__":
    metric, part, work = sys.argv[1:4]
    here = os.path.dirname(os.path.abspath(__file__))
    for name in ("product", "one_piece"):
        target = os.path.join(work, name)
        if not os.path.exists(target) or os.path.getmtime(target) < os.path.getmtime(os.path.join(here, name + ".c")):
            subprocess.run(["cc", "-O3", "-o", target, os.path.join(here, name + ".c"), "-lm", "-lpthread"], check=True)
    if part != "test":
        print("%s, d=%d" % (metric, DEPTH[metric]))
    {"test": test, "one": one, "wings": wings, "mixed": mixed, "colour": colour, "large": large}[part](work, metric)
