#!/usr/bin/env python3
"""Exact per-corner-configuration counting bound for the 4x4x4.  Standard library only; every count is a
Python int and no floating point is used anywhere (elapsed times are integer seconds).

Usage:  corner_exact.py              BTM at L=29, then SSTM at L=32
        corner_exact.py METRIC L ... any metric (BTM, SSTM, OBTM) and length

Argument.  Hold the DBL corner fixed, i.e. work modulo whole-cube rotation.  Turning the layers of one axis
gives Z4^4 / diagonal = Z4^3.  Any sequence of at most L moves regroups, without getting longer, into a
canonical word: non-trivial axis elements ("syllables"), neighbours on different axes, of total cost <= L.
So every position within L moves of solved is the endpoint of at least one canonical word of cost <= L.
Exactly F = N4/3674160 positions share any given corner configuration.  If fewer than F canonical words of
cost <= L end on some corner configuration, one of its positions needs at least L+1 moves.

Corner state = (p, o): cubie i sits at position p[i] with twist o[i], i = 0..6.  Its index is
rank(p)*729 + sum(o[i]*3^i, i<6); o[6] is determined because the twists sum to 0 mod 3.
"""
import gc, sys, time
from fractions import Fraction
from itertools import permutations, product
from math import factorial
from array import array

N4 = 7401196841564901869874093974498574336000000000
NC = 5040 * 729
AXPOLY = {'BTM': [18, 43, 2], 'SSTM': [12, 45, 6], 'OBTM': [9, 27, 27]}   # also proved in lean/GodsNumber


def check(ok, what):
    """like assert, but not disabled by python -O"""
    if not ok:
        raise SystemExit('CHECK FAILED: ' + what)


check(N4 == factorial(7) * 3**6 * factorial(24)**2 // factorial(4)**6, 'N4 formula')
check(N4 % NC == 0, 'N4 divisible by the number of corner states')
F = N4 // NC
check(F == 2014391545704297545527166474649600000000, 'F')


# ---------------------------------------------------------------- corner group
def quarter(ax, v):
    """quarter turn about axis ax applied to a vector"""
    a, b = (ax + 1) % 3, (ax + 2) % 3
    w = list(v)
    w[a], w[b] = -v[b], v[a]
    return tuple(w)


def facelets(v):
    """outward normals of corner v in a rotation-consistent cyclic order, starting with the axis-0 one"""
    order = (0, 1, 2) if v[0] * v[1] * v[2] > 0 else (0, 2, 1)
    return [tuple(v[i] if i == k else 0 for i in range(3)) for k in order]


def corner_generators():
    """for each axis: position map and twist added, for a quarter turn of the layer opposite DBL"""
    V = [v for v in product((1, -1), repeat=3) if v != (-1, -1, -1)]
    gens = []
    for ax in range(3):
        pos, tw = list(range(7)), [0] * 7
        for i, v in enumerate(V):
            if v[ax] == 1:
                w = quarter(ax, v)
                fv, fw = facelets(v), facelets(w)
                pos[i] = V.index(w)
                tw[i] = fw.index(quarter(ax, fv[0]))
                check(all(fw.index(quarter(ax, fv[k])) == (k + tw[i]) % 3 for k in range(3)), 'cyclic order')
        check(sum(p != i for i, p in enumerate(pos)) == 4, 'a turn moves 4 corners')
        check(sum(tw) % 3 == 0, 'total twist preserved')
        gens.append((pos, tw))
    return gens


def turn_tables():
    """T[ax][a][s] = state s followed by a quarter turns of the top layer of axis ax (a = 1, 2, 3)"""
    perms = list(permutations(range(7)))
    rank = {p: k for k, p in enumerate(perms)}
    T = []
    for pos, tw in corner_generators():
        addtab = {}                              # twist vector added -> map on the 729 orientation codes
        t = array('i')
        for p in perms:
            base = rank[tuple(pos[x] for x in p)] * 729
            d = tuple(tw[x] for x in p[:6])
            if d not in addtab:
                addtab[d] = [sum((k // 3**i + d[i]) % 3 * 3**i for i in range(6)) for k in range(729)]
            t.extend([base + x for x in addtab[d]])
        t2 = array('i', [t[x] for x in t])
        t3 = array('i', [t[x] for x in t2])
        check(len(t) == NC and len(set(t)) == NC, 'turn is a bijection')
        check(all(t[x] == s for s, x in enumerate(t3)), 'turn has order 4')
        T.append((None, t, t2, t3))
    return T


def check_group(T, start):
    """BFS with half-turn-metric moves: must reach all states, with the known 2x2x2 depth of 11"""
    seen = bytearray(NC)
    seen[start] = 1
    front, total, depth = [start], 1, 0
    while front:
        nxt = []
        for ax in range(3):
            for a in (1, 2, 3):
                t = T[ax][a]
                for s in front:
                    x = t[s]
                    if not seen[x]:
                        seen[x] = 1
                        nxt.append(x)
        front = nxt
        total += len(nxt)
        depth += bool(nxt)
    check(total == NC and depth == 11, 'the turns generate all corner states, 2x2x2 diameter 11')


# ---------------------------------------------------------------- axis polynomial
def axis_counts(metric):
    """C[a][c] = number of non-trivial elements of Z4^4/diagonal with cost c and corner action a.
    Representatives have layer 0 (the one holding DBL) at 0; the corner action is then layer 3."""
    allowed = {'BTM': lambda i, j: True, 'SSTM': lambda i, j: i == j, 'OBTM': lambda i, j: i == 0 or j == 3}[metric]
    blocks = [(i, j) for i in range(4) for j in range(i, 4) if (i, j) != (0, 3) and allowed(i, j)]
    norm = lambda v: tuple((x - v[0]) % 4 for x in v)
    moves = {norm([q if i <= l <= j else 0 for l in range(4)]) for i, j in blocks for q in (1, 2, 3)}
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
    check(len(cost) == 64, 'axis group has 64 elements')
    C = [[0] * (max(cost.values()) + 1) for _ in range(4)]
    for v, c in cost.items():
        if c:
            C[v[3]][c] += 1
    A = [sum(col) for col in zip(*C)]
    check(sum(A) == 63 and A[1:] == AXPOLY[metric], 'axis polynomial')
    return C, A


# ---------------------------------------------------------------- counting
def combine(terms):
    """sum of k*vector over (k, vector) terms"""
    if len(terms) == 1:
        (j, u), = terms
        return [j * x for x in u]
    if len(terms) == 2:
        (j, u), (k, v) = terms
        return [j * x + k * y for x, y in zip(u, v)]
    (j, u), (k, v), (l, w) = terms[:3]
    out = [j * x + k * y + l * z for x, y, z in zip(u, v, w)]
    for k, v in terms[3:]:
        out = [x + k * y for x, y in zip(out, v)]
    return out


def dec(num, den, digits=12):
    """num/den truncated (rounded down) to a decimal string, integers only"""
    q = num * 10**digits // den
    return f'{q // 10**digits}.{q % 10**digits:0{digits}d}'


def ball_counts(metric, L, T, start, log=None):
    """cum[s] = number of canonical words of cost <= L ending at corner state s"""
    C, A = axis_counts(metric)
    top = len(A) - 1
    delta = [0] * NC
    delta[start] = 1
    # before[m][a]: words of cost m whose last syllable is not on axis a (the empty word qualifies for every a)
    before = {0: (delta, delta, delta)}
    cum = delta
    E = [0] * (L + 1)                            # scalar recurrence for the total, one last axis
    ball = 1
    t0 = time.monotonic_ns()
    for n in range(1, L + 1):
        W = []                                   # W[a][s]: words of cost n, last syllable on axis a, ending at s
        for ax in range(3):
            made, src = {}, []
            for a in range(4):                   # equal rows of C give equal vectors: build each once
                key = tuple(C[a][c] if c <= n else 0 for c in range(1, top + 1))
                if key not in made:
                    terms = [(k, before[n - c][ax]) for c, k in enumerate(key, 1) if k]
                    made[key] = combine(terms) if terms else [0] * NC
                src.append(made[key])
            # value at s comes from the state that a quarter turns carry to s, i.e. from (4-a) turns of s
            inv = T[ax]
            W.append([w + x + y + z for w, x, y, z in zip(
                src[0], map(src[1].__getitem__, inv[3]), map(src[2].__getitem__, inv[2]),
                map(src[3].__getitem__, inv[1]))])
            del made, src
        X, Y, Z = W
        before.pop(n - top, None)
        before[n] = ([y + z for y, z in zip(Y, Z)], [x + z for x, z in zip(X, Z)], [x + y for x, y in zip(X, Y)])
        cum = [c + x + r for c, x, r in zip(cum, X, before[n][0])]
        E[n] = (A[n] if n <= top else 0) + 2 * sum(A[c] * E[n - c] for c in range(1, min(top, n - 1) + 1))
        check(sum(X) == sum(Y) == sum(Z) == E[n], f'total at cost {n}')
        ball += 3 * E[n]
        del W, X, Y, Z
        if log:
            log(f'  cost {n:2d} done, {(time.monotonic_ns() - t0) // 10**9} s')
    check(sum(cum) == ball, 'sum over corner states equals ballBound')
    return C, A, cum, ball


def report(metric, L, T, start, log):
    C, A, cum, ball = ball_counts(metric, L, T, start, log)
    m = min(cum)
    s = cum.index(m)
    code = s % 729
    o = [code // 3**i % 3 for i in range(6)]
    o.append(-sum(o) % 3)
    p = next(q for k, q in enumerate(permutations(range(7))) if k == s // 729)
    r = Fraction(m, F)
    print(f'\n{metric}, L = {L}')
    print('  axis elements by corner action (rows, quarter turns 0-3) and cost 1..:', [row[1:] for row in C],
          ' total', A[1:])
    print(f'  total words, cost <= {L}  = {ball}   (summed over corner states = ballBound: OK)')
    print(f'  N4                       = {N4}')
    print(f'  total / N4               = {dec(ball, N4)}...')
    print(f'  minimum over corners     = {m}')
    print(f'  F = N4/3674160           = {F}')
    print(f'  min / F                  = {dec(m, F)}...  = {r.numerator}/{r.denominator}')
    print(f'  attained by {cum.count(m)} corner state(s), first: positions {p}, twists {tuple(o)}')
    print(f'  corner states with fewer than F words: {sum(x < F for x in cum)} of {NC}')
    if m < F:
        print(f'  min < F: at least {F - m} positions with that corner state need more than {L} moves.')
        print(f'  ==> {metric} lower bound {L + 1}', flush=True)
    else:
        print(f'  min >= F: no conclusion at L = {L}.', flush=True)


def main(argv):
    if len(argv) % 2 or any(m not in AXPOLY for m in argv[::2]) or any(not x.isdigit() for x in argv[1::2]):
        raise SystemExit(__doc__)
    jobs = [(m, int(l)) for m, l in zip(argv[::2], argv[1::2])] or [('BTM', 29), ('SSTM', 32)]
    gc.disable()                                 # only speed: the big lists hold ints, there are no cycles
    log = lambda msg: print(msg, file=sys.stderr, flush=True)
    print('axis elements by corner action (rows, quarter turns 0-3) and cost 1..:')
    for metric in AXPOLY:
        C, A = axis_counts(metric)
        print(f'  {metric:5s}', [row[1:] for row in C], ' total', A[1:])
    T = turn_tables()
    start = 0                                    # identity permutation has rank 0, zero twist has code 0
    check_group(T, start)
    print(f'corner group: {NC} states, all reached; 2x2x2 half-turn diameter 11: OK', flush=True)
    for metric, L in jobs:
        report(metric, L, T, start, log)


if __name__ == '__main__':
    main(sys.argv[1:])
