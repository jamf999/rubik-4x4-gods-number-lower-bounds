#!/usr/bin/env python3
"""Can a wing quotient improve the per-corner counting bound for the 4x4x4?   Standard library only.

Usage:  wing_orbit_analysis.py [METRIC ...] [--k K] [--samples S] [--workers W] [--no-corners]
        METRIC   BTM, SSTM, OBTM                          (default BTM)
        --k K    largest number of tracked wings, 1..4    (default 3; 4 adds a few minutes and tries 3 sets)
        --samples S      random words per corner class in part 4   (default 200000)
        --workers W      processes (default: cores - 1, at most 8); part 4 needs about 2 GB in all
        --no-corners     only parts 1-3 (seconds instead of minutes)

Conventions are those of corner_exact.py, which is imported for the corner tables and constants: DBL is held fixed,
an axis element is v = (0, w1, w2, w3) in Z4^4/diagonal, w3 is the layer that moves corners, a "word" is a canonical
sequence of axis elements (neighbours on different axes) and its cost is the number of moves.

THE CRITERION.  Let a quotient have Q states, each holding N4/Q positions, and let W_L(q) be the number of words of
cost <= L ending at q.  L+1 is a lower bound as soon as W_L(q) < N4/Q for one q, that is as soon as
        fill(q) := W_L(q)*Q/N4  =  [total(L)/N4] * [W_L(q)/average]   <  1.
total(L)/N4 is the same for EVERY quotient; it is multiplied by about 38 (BTM) per extra move.  A finer quotient helps
only through the second factor, the unevenness of the hits.  So the question is not whether an axis element is visible
in the quotient but whether some state is hit total(L)/N4 times less often than the average one.

What is exact and what is not:
  parts 1-3  exact integers (growth rates and printed ratios are rounded)
  part 4     corner and corner x wing-parity counts: float64;  corner x wing-pair: random sampling, NOT a proof
"""
import sys
sys.dont_write_bytecode = True
import gc, math, os, random, time
import multiprocessing as mp
from array import array
from collections import Counter, defaultdict
from itertools import combinations, permutations, product
from operator import add, eq, itemgetter

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import corner_exact as ce
from corner_exact import N4, NC, check

COORD = (-3, -1, 1, 3)                                   # coordinate of layer 0..3
ALLOWED = {'BTM': lambda i, j: True, 'SSTM': lambda i, j: i == j, 'OBTM': lambda i, j: i == 0 or j == 3}
CRITICAL = {'BTM': 30, 'SSTM': 33, 'OBTM': 35}           # first depth at which per-corner counting gives nothing
CTX = mp.get_context('fork')                             # children share the big tables without copying
WORKERS = max(1, min(8, (os.cpu_count() or 2) - 1))


# ------------------------------------------------------------------------------------------ wings and axis elements
SLOTS = [p for p in product(COORD, repeat=3) if sorted(map(abs, p)) == [1, 3, 3]]
SLOT = {p: i for i, p in enumerate(SLOTS)}
check(len(SLOTS) == 24, '24 wing slots')


def wing_perm(ax, v):
    """perm[i] = slot reached from slot i when layer l of axis ax makes v[l] quarter turns"""
    out = []
    for p in SLOTS:
        for _ in range(v[COORD.index(p[ax])]):
            p = ce.quarter(ax, p)
        out.append(SLOT[p])
    return tuple(out)


def axis_costs(metric):
    """cost of each non-trivial (0, w1, w2, w3)"""
    norm = lambda v: tuple((x - v[0]) % 4 for x in v)
    moves = {norm([q if i <= l <= j else 0 for l in range(4)]) for i in range(4) for j in range(i, 4)
             if (i, j) != (0, 3) and ALLOWED[metric](i, j) for q in (1, 2, 3)}
    zero = (0, 0, 0, 0)
    cost, front = {zero: 0}, [zero]
    while front:
        nxt = []
        for v in front:
            for m in moves:
                w = norm([x + y for x, y in zip(v, m)])
                if w not in cost:
                    cost[w] = cost[v] + 1
                    nxt.append(w)
        front = nxt
    del cost[zero]
    C, _ = ce.axis_counts(metric)                        # agreement with the table used by corner_exact.py
    mine = Counter((v[3], c) for v, c in cost.items())
    check(all(mine[a, c] == C[a][c] for a in range(4) for c in range(1, len(C[a]))), 'cost table')
    return cost


def cycles(p):
    seen, out = set(), []
    for i in range(len(p)):
        n = 0
        while i not in seen:
            seen.add(i)
            i = p[i]
            n += 1
        if n > 1:
            out.append(n)
    return sorted(out, reverse=True)


PERM = {(ax, (0,) + w): wing_perm(ax, (0,) + w) for ax in range(3) for w in product(range(4), repeat=3)}
ODD = {key: sum(n - 1 for n in cycles(p)) % 2 for key, p in PERM.items()}
check(all(ODD[ax, v] == (v[1] + v[2]) % 2 for ax, v in PERM), 'only quarter turns of inner slices are odd on wings')


def falling(n, k):
    return math.prod(range(n - k + 1, n + 1))


def part1(metric, cost):
    print('\n1. The 15 non-trivial corner-fixing axis elements (w3 = 0), wing action')
    print('   w1 w2  cost  cycle type  parity  wings fixed   share of k-tuples of slots left in place, k = 1..4')
    even = 0
    for v in sorted((v for v in cost if v[3] == 0), key=lambda v: (cost[v], v)):
        types = {tuple(cycles(PERM[ax, v])) for ax in range(3)}
        check(len(types) == 1 and types != {()}, 'same non-trivial cycle type on every axis')
        cyc = types.pop()
        fix = 24 - sum(cyc)
        even += not ODD[0, v]
        share = '  '.join(f'{falling(fix, k) / falling(24, k):.3f}' for k in range(1, 5))
        print(f'   {v[1]:2d} {v[2]:2d}  {cost[v]:4d}  {"+".join(map(str, cyc)):10s}  {"odd " if ODD[0, v] else "even"}'
              f'    {fix:2d}            {share}')
    print('   Acting as the identity on the whole quotient (invisible):')
    print(f'     corners alone 15 of 15;  with wing parity {even} of 15;  with k tracked wings, any k >= 1: 0 of 15')
    print('   So every element becomes visible already at k = 1, yet each one still leaves most tuples in place.')


# ------------------------------------------------------------------------------------------ total growth, parity
def growth(poly):
    """largest |1/z| over the roots of 1 + P(z) = 0 or 1 - 2P(z) = 0, the poles of the word series twisted by a
    one-dimensional character with axis polynomial P (each root found by Durand-Kerner)"""
    best = 0.0
    for lead in (-2, 1):                                 # x^d + lead*(P1 x^(d-1) + ... + Pd), x = 1/z
        co = [1] + [lead * c for c in poly]
        d = len(poly)
        r = [(0.4 + 0.9j) ** i * (1 + max(map(abs, co))) for i in range(d)]
        for _ in range(2000):
            for i in range(d):
                num = 0
                for c in co:
                    num = num * r[i] + c
                den = 1
                for j in range(d):
                    if j != i:
                        den *= r[i] - r[j]
                r[i] -= num / den
        best = max(best, max(map(abs, r)))
    return best


def totals(poly, L):
    """number of words of each exact cost 0..L (for a signed poly: the character sum)"""
    E = [0] * (L + 1)
    for n in range(1, L + 1):
        E[n] = (poly[n - 1] if n <= len(poly) else 0) + 2 * sum(poly[c - 1] * E[n - c]
                                                               for c in range(1, min(len(poly), n - 1) + 1))
    return [1] + [3 * e for e in E[1:]]


def part2(metric, cost, L):
    top = max(cost.values())
    plain = [sum(c == n for c in cost.values()) for n in range(1, top + 1)]
    sign = [sum((-1) ** ODD[0, v] for v, c in cost.items() if c == n) for n in range(1, top + 1)]
    g, h = growth(plain), growth(sign)
    tot, dev = sum(totals(plain, L)), sum(totals(sign, L))
    print('\n2. Totals, and wing parity alone (approach B)')
    print(f'   axis polynomial {plain}: words grow by {g:.3f} per move. This top rate is the same for every quotient.')
    ball = 0
    for n, w in enumerate(totals(plain, L + 1)):
        ball += w
        if n >= L - 2:
            print(f'     total({n})/N4 = {ball / N4:10.4f}')
    print(f'   signed by wing parity {sign}: {h:.3f} per move, {h / g:.3f} of the top rate.')
    print(f'   At L = {L} the rarer parity class has 1 - {abs(dev) / tot:.1e} of the average: parity alone is useless.')
    return g


# ------------------------------------------------------------------------------------------ wings only, exact
class Tuples:
    """action of all axis elements on ordered k-tuples of distinct wing slots"""

    def __init__(self, k, cost):
        self.k = k
        self.states = list(permutations(range(24), k))
        self.index = {t: i for i, t in enumerate(self.states)}
        self.top = max(cost.values())
        code = [sum(x * 24**i for i, x in enumerate(t)) for t in self.states]
        rank = dict(zip(code, range(len(code))))
        cols = list(zip(*self.states))
        # pull[ax][c]: for every element g of cost c, a getter that carries a vector u to s -> u[g s]
        # (g and its inverse have equal cost, so summing over g or over inverses is the same)
        self.pull = [defaultdict(list) for _ in range(3)]
        for ax in range(3):
            for v, c in cost.items():
                p = PERM[ax, v]
                acc = [p[x] for x in cols[0]]
                for i in range(1, k):
                    q = [x * 24**i for x in p]
                    acc = list(map(add, acc, map(q.__getitem__, cols[i])))
                self.pull[ax][c].append(itemgetter(*map(rank.__getitem__, acc)))

    def spheres(self, home, L):
        """yields, for n = 0..L, the exact number of words of cost n that carry the wings `home` to each tuple"""
        S = len(self.states)
        e = [0] * S
        e[self.index[home]] = 1
        before = {0: (e, e, e)}                          # words whose last syllable is not on the given axis
        yield e
        for n in range(1, L + 1):
            W = []
            for ax in range(3):
                parts = [get(before[n - c][ax]) for c in range(1, min(self.top, n) + 1) for get in self.pull[ax][c]]
                W.append(list(map(sum, zip(*parts))))
            X, Y, Z = W
            before.pop(n - self.top, None)
            before[n] = (list(map(add, Y, Z)), list(map(add, X, Z)), list(map(add, X, Y)))
            yield list(map(add, X, before[n][0]))

    def balls(self, home, depths):
        cum = [0] * len(self.states)
        out = {}
        for n, s in enumerate(self.spheres(home, max(depths))):
            cum = list(map(add, cum, s))
            if n in depths:
                out[n] = cum
        return out

    def second_rate(self, home, n0=36, n1=48):
        """growth per move of the largest deviation from uniform"""
        S, dev = len(self.states), {}
        for n, s in enumerate(self.spheres(home, n1)):
            if n in (n0, n1):
                t = sum(s)
                dev[n] = max(abs(S * x - t) for x in s)
        return math.exp((math.log(dev[n1]) - math.log(dev[n0])) / (n1 - n0))


def brute_check(tab, cost, home, depth=3):
    """explicit enumeration of all words of cost <= depth"""
    want = Counter()

    def go(t, last, left):
        want[t] += 1
        for ax in range(3):
            if ax != last:
                for v, c in cost.items():
                    if c <= left:
                        go(tuple(PERM[ax, v][x] for x in t), ax, left - c)
    go(home, None, depth)
    got = tab.balls(home, {depth})[depth]
    check(all(want[t] == got[i] for i, t in enumerate(tab.states)), 'recurrence agrees with brute force')
    return sum(want.values())


def home_orbits(k):
    """k-subsets of wings up to the 6 cube symmetries that fix DBL (they permute the axes and preserve all costs)"""
    sym = [[SLOT[tuple(p[i] for i in s)] for p in SLOTS] for s in permutations(range(3))]
    seen, reps = set(), []
    for h in combinations(range(24), k):
        if h not in seen:
            reps.append(h)
            seen.update(tuple(sorted(s[x] for x in h)) for s in sym)
    return reps


TAB = None


def _home_job(args):
    home, depths = args
    out = {}
    for n, b in TAB.balls(home, depths).items():
        m = min(b)
        out[n] = (m, sum(b), TAB.states[b.index(m)])
    return home, out


def name(t):
    return ' '.join('(' + ','.join(f'{x:+d}' for x in SLOTS[i]) + ')' for i in t)


def part3(metric, cost, L, kmax, top_rate):
    global TAB
    print('\n3. Tracking k wings, corners ignored (approach A), exact counts')
    print('   k  states   home sets tried   L   lowest W_L/average   lowest fill   proves')
    best, depths = None, {L - 2, L - 1, L}
    for k in range(1, kmax + 1):
        TAB = Tuples(k, cost)
        if k <= 2:
            homes = home_orbits(k)
            how = f'{len(homes)} (all)'
            n = brute_check(TAB, cost, homes[0])
        else:                                            # extend the worst smaller set by one wing
            homes = [tuple(sorted(best + (x,))) for x in range(24) if x not in best]
            if k == 4:
                homes = sorted(homes, key=lambda h: sum(sum(SLOTS[x]) for x in h))[:3]   # nearest to DBL
            how = f'{len(homes)} (greedy)'
        if len(homes) > 1 and WORKERS > 1:
            with CTX.Pool(min(WORKERS, 3) if k == 4 else WORKERS) as pool:
                res = pool.map(_home_job, [(h, depths) for h in homes], chunksize=1)
        else:
            res = [_home_job((h, depths)) for h in homes]
        S = len(TAB.states)
        for d in sorted(depths):
            home, o = min(res, key=lambda r: r[1][d][0])
            m, t, end = o[d]
            print(f'   {k}  {S:6d}   {how:15s}  {d:2d}   {m * S / t:18.5f}   {m * S / N4:11.4f}   '
                  + (f'>= {d + 1}' if m * S < N4 else 'nothing'))
        best = home
        print(f'      worst case at L = {L}: wings from {name(home)}')
        print(f'      {"":22s} sent to {name(end)}', flush=True)
        if k <= 2:
            r = TAB.second_rate(home)
            print(f'      brute force to cost 3 agrees ({n} words). Deviations grow by {r:.2f} per move, '
                  f'{r / top_rate:.3f} of the top rate.')
    TAB = None


# ------------------------------------------------------------------------------------------ corners, float64
def diagonal_rotation(T):
    """R with R[solved] = solved and R[T[ax][a][s]] = T[ax+1][a][R[s]]: conjugation by the third-turn of the cube about
    the diagonal through DBL.  Counts for axis ax at s equal counts for axis ax+1 at R[s], so one axis is enough."""
    R = array('i', [-1]) * NC
    R[0] = 0
    front = [0]
    while front:
        nxt = []
        for s in front:
            r = R[s]
            for ax in range(3):
                x = T[ax][1][s]
                if R[x] < 0:
                    R[x] = T[(ax + 1) % 3][1][r]
                    nxt.append(x)
        front = nxt
    for ax in range(3):                                  # the defining property, for every state and axis
        check(all(map(eq, map(R.__getitem__, T[ax][1]), map(T[(ax + 1) % 3][1].__getitem__, R))), 'rotation symmetry')
    R2 = array('i', map(R.__getitem__, R))
    check(all(R[x] == s for s, x in enumerate(R2)), 'rotation has order 3')
    return R, R2


def corner_run(T, rot, cost, L, rate, signed):
    """float64 word counts for every corner state; counts of cost n are held divided by rate^n.
    signed: weight each word by its wing parity.
    Returns the ball counts / rate^L, float32 tables[n] (words of cost n whose last syllable is not on axis 0;
    None if signed), and the growth per move of the deviation from uniform over the last 6 moves."""
    R, R2 = rot
    top = max(cost.values())
    C = [[0.0] * (top + 1) for _ in range(4)]
    plain = [0] * top
    for v, c in cost.items():
        w = (-1) ** (ODD[0, v] * signed)
        C[v[3]][c] += w / rate**c
        plain[c - 1] += w
    mean = [t / rate**n / NC for n, t in enumerate(totals(plain, L))]
    e = array('d', bytes(8 * NC))
    e[0] = 1.0
    before = {0: e}                                      # last syllable not on axis 0
    ball = array('d', [x * rate**-L for x in e])
    tables, dev = None if signed else [array('f', e)], {}
    for n in range(1, L + 1):
        cols = []
        for a in range(4):
            terms = [(C[a][c], before[n - c]) for c in range(1, min(top, n) + 1) if C[a][c]]
            vec = array('d', ce.combine(terms) if terms else bytes(8 * NC))
            cols.append(map(vec.__getitem__, T[0][4 - a]) if a else vec)     # pull back along the inverse turn
        X = array('d', [w + x + y + z for w, x, y, z in zip(*cols)])         # last syllable on axis 0
        before.pop(n - top, None)
        B = before[n] = array('d', map(add, map(X.__getitem__, R2), map(X.__getitem__, R)))
        f = rate ** (n - L)
        ball = array('d', [b + f * (x + y) for b, x, y in zip(ball, X, B)])
        if tables:
            tables.append(array('f', B))
        if n in (L - 6, L):
            m = mean[n]
            dev[n] = math.fsum((x + y - m) ** 2 for x, y in zip(X, B))
    if not signed:
        want = sum(m * rate ** (n - L) for n, m in enumerate(mean)) * NC
        check(abs(math.fsum(ball) / want - 1) < 1e-9, 'corner counts add up to the total')
    return ball, tables, rate * (dev[L] / dev[L - 6]) ** (1 / 12)


def _signed_job(conn, *args):
    ball, _, r = corner_run(*args, True)
    conn.send_bytes(ball.tobytes())
    conn.send(r)
    conn.close()


# ------------------------------------------------------------------------------------------ sampling
SAMPLER = None
PAIRS = list(combinations(range(24), 2))


def _sample_job(args):
    """draw random words of cost <= L with a prescribed corner effect, all such words equally likely.
    The word runs from corner state `start` to solved; tables[r][to0[ax][s]] counts the words of cost r from s to
    solved whose first syllable is not on ax (word reversal, axis symmetry), which gives the exact probability of each next syllable."""
    seed, start, num = args
    tables, to0, options, classes, L, rate = SAMPLER
    rnd = random.Random(seed).random
    # words of cost n >= 1 are counted by two of the three vectors
    w = [(sum(tables[n][m[start]] for m in to0) / (2 if n else 3)) * rate ** (n - L) for n in range(L + 1)]
    hist = [0] * (len(PAIRS) * 576)
    cells = [(j * 576, x, y) for j, (x, y) in enumerate(PAIRS)]
    odd = 0
    for _ in range(num):
        u = rnd() * sum(w)
        for r, x in enumerate(w):
            u -= x
            if u < 0 and x:
                break
        s, last, wings = start, 3, range(24)
        while r:
            acc, cum, opts = 0.0, [], []
            for o in options[last]:
                c = o[2]
                if c <= r:
                    acc += o[3] * tables[r - c][to0[o[0]][o[4][s]]]
                    cum.append(acc)
                    opts.append(o)
            u = rnd() * acc
            for i, x in enumerate(cum):
                if u < x:
                    break
            last, a, c, _w, t = opts[i]
            s = t[s]
            r -= c
            group = classes[last, a, c]
            p = group[int(rnd() * len(group))]
            wings = [p[x] for x in wings]
        check(s == 0, 'sampled word ends at the solved corner state')
        odd += sum(n - 1 for n in cycles(wings)) % 2
        for base, x, y in cells:
            hist[base + 24 * wings[x] + wings[y]] += 1
    return array('l', hist).tobytes(), odd


def log10_tail(m, mean, cells):
    """log10 of an upper bound (Chernoff, times number of cells) on P(some Poisson(mean) count is >= m), m > mean"""
    return (m - mean - m * math.log(m / mean)) / math.log(10) + math.log10(cells)


def part4(metric, T, cost, L, samples, rate):
    global SAMPLER
    print('\n4. Corners combined with wings', flush=True)
    t0 = time.monotonic()
    identity = array('i', range(NC))
    rot = diagonal_rotation(T)
    rx, tx = CTX.Pipe(False)
    child = CTX.Process(target=_signed_job, args=(tx, T, rot, cost, L, rate))
    child.start()
    tx.close()
    ball, tables, r2 = corner_run(T, rot, cost, L, rate, False)
    signed = array('d')
    signed.frombytes(rx.recv_bytes())
    rs = rx.recv()
    child.join()
    unit = rate**L / (N4 / NC)                           # ball * unit = fill
    lo = min(ball)
    joint = min(b - abs(g) for b, g in zip(ball, signed))
    print(f'   corners alone, L = {L}: lowest fill {lo * unit:.4f}   (deviations grow by about {r2:.1f} per move, '
          f'{r2 / rate:.2f} of the top rate)')
    print(f'   corners x wing parity:  lowest fill {joint * unit:.4f}   (parity part grows by about {rs:.1f} per move)')
    need = 1 / (lo * unit)
    print(f'   A bound of {L + 1} needs some state with fill < 1: in the worst corner class, a wing state hit less than '
          f'{need:.3f} times the average.   [{time.monotonic() - t0:.0f} s]', flush=True)

    top = max(cost.values())
    C = Counter((v[3], c) for v, c in cost.items())
    options = [[(ax, a, c, C[a, c] / rate**c, T[ax][a] if a else identity)
                for ax in range(3) if ax != last for a in range(4) for c in range(1, top + 1) if C[a, c]]
               for last in range(4)]
    classes = {(ax, a, c): [PERM[ax, v] for v in cost if v[3] == a and cost[v] == c]
               for ax in range(3) for a, c in C}
    SAMPLER = (tables, (identity, rot[1], rot[0]), options, classes, L, rate)
    order = sorted(range(NC), key=ball.__getitem__)
    chosen = [('rarest class', order[0]), ('1% quantile', order[NC // 100]), ('median class', order[NC // 2]),
              ('corners solved', 0)]
    del order
    print(f'   corners x every pair of wings (k = 2, 552 states per corner class), {samples} random words per class.')
    print('   Estimates, not proofs.  "lowest": the 20 rarest cells of one half of the sample, measured in the other.')
    print('   corner class     corner fill   P(odd) seen/exact   lowest W/average   => joint fill   fill<1 excluded, log10 p')
    cells = len(PAIRS) * 552
    fills = []
    for label, s in chosen:
        per = samples // (2 * WORKERS)
        jobs = [(f'{metric}-{label}-{i}', s, per) for i in range(2 * WORKERS)]
        with CTX.Pool(WORKERS) as pool:
            res = pool.map(_sample_job, jobs, chunksize=1)
        halves = []
        for part in (res[::2], res[1::2]):
            h = [0] * (len(PAIRS) * 576)
            for raw, _ in part:
                a = array('l')
                a.frombytes(raw)
                h = list(map(add, h, a))
            halves.append(h)
        num = 2 * WORKERS * per
        A, B = halves
        valid = [i for i in range(len(A)) if i % 576 // 24 != i % 576 % 24]
        check(len(valid) == cells and sum(A) + sum(B) == num * len(PAIRS), 'histogram size')
        pick = sorted(valid, key=A.__getitem__)[:20]
        low = sum(B[i] for i in pick) / 20 / (num / 2 / 552)
        m = min(A[i] + B[i] for i in valid)
        fill = ball[s] * unit
        limit = num / 552 / fill                         # expected count of a cell whose fill is exactly 1
        p = f'{log10_tail(m, limit, cells):.0f}' if m > limit else 'no'
        odd = sum(o for _, o in res) / num
        exact = (1 - signed[s] / ball[s]) / 2
        check(abs(odd - exact) < 6 * 0.5 / math.sqrt(num), 'sampled wing parity agrees with the parity recurrence')
        print(f'   {label:15s}  {fill:11.4g}   {odd:.4f} / {exact:.4f}     {low:16.3f}   {low * fill:14.4g}   {p:>12s}',
              flush=True)
        fills.append(low * fill)
    SAMPLER = None
    return lo * unit, joint * unit, fills


# ------------------------------------------------------------------------------------------ driver
def main(argv):
    global WORKERS
    metrics, kmax, samples, corners = [], 3, 200000, True
    it = iter(argv)
    for a in it:
        if a in ALLOWED:
            metrics.append(a)
        elif a == '--k':
            kmax = int(next(it))
        elif a == '--samples':
            samples = int(next(it))
        elif a == '--workers':
            WORKERS = max(1, int(next(it)))
        elif a == '--no-corners':
            corners = False
        else:
            raise SystemExit(__doc__)
    if not 1 <= kmax <= 4:
        raise SystemExit(__doc__)
    gc.disable()
    T = ce.turn_tables() if corners else None
    for metric in metrics or ['BTM']:
        L = CRITICAL[metric]
        print(f'\n==== {metric}: per-corner counting proves >= {L}; is {L + 1} within reach (depth L = {L})? ====')
        cost = axis_costs(metric)
        part1(metric, cost)
        rate = part2(metric, cost, L)
        part3(metric, cost, L, kmax, rate)
        if corners:
            alone, parity, fills = part4(metric, T, cost, L, samples, rate)
            print(f'\n   {metric} summary at L = {L} (a fill below 1 is needed for a bound of {L + 1}):')
            print(f'     corners {alone:.3f};  corners x parity {parity:.3f};  corners x wing pair, estimate {min(fills):.3f}')
            if min(alone, parity, min(fills)) >= 1:
                print(f'     Corners x wing pair is estimated to fail at the same depth as corners alone, L = {L}: the bound '
                      f'stays {L}.\n     Recommendation: keep the corner quotient; parity or a few tracked wings do not '
                      f'pay for the extra states.')
            else:
                print('     A state with fill < 1 may exist: worth an exact count.')


if __name__ == '__main__':
    main(sys.argv[1:])
