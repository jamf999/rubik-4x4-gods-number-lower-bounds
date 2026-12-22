#!/usr/bin/env python3
"""Exact counting bound for the 4x4x4 (BTM) per (corner state, wing parity) class.  Standard library only;
every count is a Python int and no floating point is used.

Usage:  wing_parity_count.py [L ...]      lengths to report, default 29 30

Same argument as corner_exact.py (DBL corner fixed, canonical words of axis elements), but the quotient is
corner state x parity of the permutation of the 24 wings: 2*3674160 classes.

Wing parity of w = (w1, w2, w3).  An inner-slice quarter turn moves 4 wings (one 4-cycle, ODD).  An outer-face
quarter turn moves 8 wings (two 4-cycles, EVEN).  So the parity is w1 + w2 mod 2, NOT w1 + w2 + w3.  This is
computed below from an explicit model of the 24 wings.  The "every layer is odd" convention w1 + w2 + w3 is
really wing parity + corner parity; the corner state determines corner parity, so it only renames the classes
(s, p) -> (s, p + sign s) and gives the same multiset of counts, hence the same minimum.  Checked below too.

Class size.  N4 = 7!*3^6 (corners) * 24! (wings) * 24!/4!^6 (centres), all combinations reachable.  Exactly half of
the 24! wing arrangements have each parity, so a class holds F/2 positions, F = N4/3674160.  The bound L+1 follows
when some class count is < F/2.  Comparing a class count with F instead would NOT prove anything.

Recurrence.  With count[n][a][s, p] = words of cost n, last syllable on axis a, ending in class (s, p),
    count[n][a][s, p] = sum over (q, wp, c) of K[q][wp][c] * (count[n-c][other axes][s without the q-turn, p ^ wp]).
Put S = count[., 0] + count[., 1] and D = count[., 0] - count[., 1].  The recurrence splits exactly into the same
recurrence for S with weights K[q][0][c] + K[q][1][c] and for D with weights K[q][0][c] - K[q][1][c].  The two are
independent, so they run in two processes; then even = (S+D)/2 and odd = (S-D)/2.
"""
import sys
sys.dont_write_bytecode = True
import gc, time
import multiprocessing as mp
from array import array
from collections import Counter
from itertools import permutations, product
from corner_exact import (N4, NC, F, axis_counts, check, check_group, combine, dec, quarter, turn_tables)

check(F % 2 == 0, 'F is even')
HALF = F // 2
AX = [w for w in product(range(4), repeat=3) if any(w)]          # 63 non-trivial axis elements


# ---------------------------------------------------------------- wings and parities
def perm_parity(p):
    seen, odd = set(), 0
    for i in range(len(p)):
        n = 0
        while i not in seen:
            seen.add(i)
            i = p[i]
            n += 1
        odd ^= n > 0 and n % 2 == 0
    return int(odd)


def wing_model():
    """Q[ax][l] = permutation of the 24 wings by a quarter turn of layer l (0 holds DBL, 3 is opposite)"""
    coord = (-3, -1, 1, 3)
    V = [v for v in product(coord, repeat=3) if sorted(map(abs, v)) == [1, 3, 3]]
    check(len(V) == 24, '24 wings')
    num = {v: i for i, v in enumerate(V)}
    return [[[num[quarter(ax, v)] if v[ax] == c else i for i, v in enumerate(V)] for c in coord] for ax in range(3)]


def compose(p, q):
    """first p, then q"""
    return [q[x] for x in p]


def wing_perm(Q, ax, w):
    p = list(range(24))
    for l, k in enumerate(w, 1):
        for _ in range(k):
            p = compose(p, Q[ax][l])
    return p


def element_costs():
    """BTM cost of each non-trivial axis element (w1, w2, w3), layer 0 normalised to 0"""
    norm = lambda v: tuple((x - v[0]) % 4 for x in v)
    moves = {norm([q if i <= l <= j else 0 for l in range(4)])
             for i in range(4) for j in range(i, 4) if (i, j) != (0, 3) for q in (1, 2, 3)}
    check(len(moves) == 18, '18 moves per axis')
    cost, front = {(0,) * 4: 0}, [(0,) * 4]
    while front:
        nxt = []
        for v in front:
            for m in moves:
                w = norm([x + y for x, y in zip(v, m)])
                if w not in cost:
                    cost[w] = cost[v] + 1
                    nxt.append(w)
        front = nxt
    check(len(cost) == 64, '64 axis elements')
    return {v[1:]: c for v, c in cost.items() if c}


def refine(cost, parity):
    """K[q][p][c] = number of axis elements with corner action q, parity p, cost c"""
    K = [[[0] * (max(cost.values()) + 1) for _ in range(2)] for _ in range(4)]
    for w in AX:
        K[w[2]][parity[w]][cost[w]] += 1
    return K


# ---------------------------------------------------------------- symmetry of the three axes
def cyclic_symmetry(T, start):
    """R with R[T[ax][a][s]] = T[ax+1][a][R[s]] for all s: the 120-degree rotation about the DBL diagonal.
    Built by propagation from the solved state, then verified on every state, so nothing is assumed."""
    R = [-1] * NC
    R[start] = start
    todo = [start]
    while todo:
        s = todo.pop()
        for ax in range(3):
            x = T[ax][1][s]
            if R[x] < 0:
                R[x] = T[(ax + 1) % 3][1][R[s]]
                todo.append(x)
    for ax in range(3):
        t, u = T[ax][1], T[(ax + 1) % 3][1]
        check(all(R[x] == u[r] for x, r in zip(t, R)), 'R carries axis ax to axis ax+1')
    R2 = [R[x] for x in R]
    check(all(R[x] == s for s, x in enumerate(R2)), 'R has order 3')
    return array('i', R), array('i', R2)


# ---------------------------------------------------------------- counting
def signed(K, sign):
    """K[q][even][c] + sign * K[q][odd][c]"""
    return [[x + sign * y for x, y in zip(*row)] for row in K]


def ball_vectors(k, lengths, T, start, sym, log=None):
    """{L: cum}, cum[s] = sum over canonical words of cost <= L ending at corner state s of the product of the
    syllable weights, where k[q][c] = total weight of the axis elements with corner action q and cost c.
    Only words whose last syllable is on axis 0 are built; the other axes follow from the symmetry, which fixes
    the solved state and preserves parity and cost:  W1[R[s]] = W0[s],  W2[R[R[s]]] = W0[s]."""
    R, R2 = sym
    A = [sum(col) for col in zip(*k)]
    top = len(A) - 1
    zero, delta = [0] * NC, [0] * NC
    delta[start] = 1
    before = {0: delta}                          # before[m]: cost m, last syllable not on axis 0
    cum, out = delta, {}
    E, ball = [0] * (max(lengths) + 1), 1
    inv = T[0]
    t0 = time.monotonic_ns()
    for n in range(1, max(lengths) + 1):
        made, src = {}, []
        for q in range(4):                       # equal rows of k give equal vectors: build each once
            key = tuple(k[q][1:])
            if key not in made:
                terms = [(k[q][c], before[n - c]) for c in range(1, min(top, n) + 1) if k[q][c]]
                made[key] = combine(terms) if terms else zero
            src.append(made[key])
        # the predecessor of s under q quarter turns is (4-q) turns of s
        X = [w + x + y + z for w, x, y, z in zip(
            src[0], map(src[1].__getitem__, inv[3]), map(src[2].__getitem__, inv[2]),
            map(src[3].__getitem__, inv[1]))]
        del made, src
        # W1[s] = W0[R^-1 s] = W0[R2[s]],  W2[s] = W0[R[s]]
        rest = [y + z for y, z in zip(map(X.__getitem__, R2), map(X.__getitem__, R))]
        cum = [c + x + r for c, x, r in zip(cum, X, rest)]
        E[n] = (A[n] if n <= top else 0) + 2 * sum(A[c] * E[n - c] for c in range(1, min(top, n - 1) + 1))
        check(sum(X) == E[n], f'total at cost {n}')
        ball += 3 * E[n]
        before.pop(n - top, None)
        before[n] = rest
        del X, rest
        if log and n % 5 == 0:
            log(f'  {log.__name__}: cost {n:2d} done, {(time.monotonic_ns() - t0) // 10**9} s')
        if n in lengths:
            check(sum(cum) == ball, 'sum over states equals the scalar recurrence')
            out[n] = cum
    return out


def split(S, D):
    """[even, odd] from S = even + odd and D = even - odd"""
    check(all((x + y) % 2 == 0 and x >= abs(y) for x, y in zip(S, D)), 'S and D are consistent')
    return [[(x + y) // 2 for x, y in zip(S, D)], [(x - y) // 2 for x, y in zip(S, D)]]


def in_background(ctx, fn, *args):
    """run fn(*args) in a forked process (tables are shared); returns a function that waits for the result"""
    recv, send = ctx.Pipe(False)
    proc = ctx.Process(target=lambda: send.send(fn(*args)), daemon=True)
    proc.start()
    send.close()

    def wait():
        try:
            res = recv.recv()
        except EOFError:
            raise SystemExit('CHECK FAILED: a worker process stopped, see its message above')
        proc.join()
        return res
    return wait


def brute_force(cost, Q, T, start, L):
    """enumerate every canonical word of cost <= L, composing real wing permutations (no parity table)"""
    elems = [[(w[2], cost[w], wing_perm(Q, ax, w)) for w in AX] for ax in range(3)]
    out, total = Counter(), 0
    stack = [(start, list(range(24)), -1, 0)]
    while stack:
        s, p, last, used = stack.pop()
        out[perm_parity(p), s] += 1
        total += 1
        for ax in range(3):
            if ax != last:
                for q, c, g in elems[ax]:
                    if used + c <= L:
                        stack.append((T[ax][q][s] if q else s, compose(p, g), ax, used + c))
    return out, total


def small_checks(K, brief, sgn, cost, Q, T, start, sym, L=3):
    S = ball_vectors(signed(K, 1), [L], T, start, sym)[L]
    D = ball_vectors(signed(K, -1), [L], T, start, sym)[L]
    alt = ball_vectors(signed(brief, -1), [L], T, start, sym)[L]
    check(all(x == (-y if sgn[s // 729] else y) for s, (x, y) in enumerate(zip(alt, D))), 'renaming of classes')
    cum = split(S, D)
    words, total = brute_force(cost, Q, T, start, L)
    check(total == sum(map(sum, cum)) and all(cum[p][s] == k for (p, s), k in words.items()), 'brute force')
    return (f'  brute force: {total} words of cost <= {L} with real wing permutations agree with the recurrence '
            f'on all {len(words)} classes reached')


# ---------------------------------------------------------------- report
def report(L, S, D, perms):
    both, cum, ball = S, split(S, D), sum(S)
    m1 = min(both)
    mins = [min(c) for c in cum]
    m = min(mins)
    wp = mins.index(m)
    s = cum[wp].index(m)
    print(f'\nBTM, L = {L}')
    print(f'  total words, cost <= {L}         = {ball}   (= ballBound: OK)')
    print(f'  total / N4                      = {dec(ball, N4)}...')
    print('  corners alone')
    print(f'    minimum                       = {m1}   ({both.count(m1)} states)')
    print(f'    class size F                  = {F}')
    print(f'    min / F                       = {dec(m1, F, 18)}...')
    print('  corners x wing parity')
    for p in range(2):
        print(f'    minimum, wing parity {("even", "odd ")[p]}     = {mins[p]}   ({cum[p].count(mins[p])} states)')
    print(f'    minimum                       = {m}')
    print(f'    attained first at               positions {perms[s // 729]}, orientation code {s % 729}, '
          f'corner parity {perm_parity(perms[s // 729])}, wing parity {wp}')
    print(f'    class size F/2                = {HALF}')
    print(f'    min / (F/2)                   = {dec(m, HALF, 18)}...   <- the ratio that matters')
    print(f'    min / F                       = {dec(m, F, 18)}...   (as asked; F is not the class size)')
    gap = max(abs(x - y) for x, y in zip(*cum))
    print(f'    max |even - odd| over corner states = {gap}  = {dec(gap, HALF, 24)}... * F/2')
    print(f'    classes with count < F/2      = {sum(x < HALF for c in cum for x in c)} of {2 * NC}'
          f'   (corners alone, count < F: {sum(x < F for x in both)} of {NC})')
    print(f'    relative gain 1 - (min/(F/2)) / (corner min/F) = {dec(m1 - 2 * m, m1 or 1, 24)}...')
    for name, a, b in (('corners alone', m1, F), ('corners x wing parity', m, HALF)):
        print(f'  {name}: ' + (f'min < class size  ==> BTM lower bound {L + 1}' if a < b else
                               f'min >= class size, no conclusion at L = {L}'), flush=True)


def main(argv):
    if any(not x.isdigit() or int(x) < 1 for x in argv):
        raise SystemExit(__doc__)
    lengths = sorted({int(x) for x in argv}) or [29, 30]
    gc.disable()                                 # only speed: the big lists hold ints, there are no cycles

    # 1. parity of the 63 axis elements, from the wing model
    Q = wing_model()
    for ax in range(3):
        for l in range(4):
            check(sum(x != i for i, x in enumerate(Q[ax][l])) == (8, 4, 4, 8)[l], 'wings moved by a layer')
            check(perm_parity(Q[ax][l]) == (0, 1, 1, 0)[l], 'parity of a layer quarter turn')
    print('wings moved by a quarter turn of layer 0, 1, 2, 3: 8, 4, 4, 8;  parity: even, odd, odd, even')
    print('(a whole-cube quarter turn is even, so wing parity is well defined with DBL held fixed)')
    parity = {w: perm_parity(wing_perm(Q, 0, w)) for w in AX}
    for w in AX:
        check(all(perm_parity(wing_perm(Q, ax, w)) == parity[w] for ax in range(3)), 'same parity on every axis')
        check(parity[w] == (w[0] + w[1]) % 2, 'wing parity = w1 + w2')
    cost = element_costs()
    C, A = axis_counts('BTM')
    K = refine(cost, parity)
    brief = refine(cost, {w: sum(w) % 2 for w in AX})
    check(all(K[q][0][c] + K[q][1][c] == C[q][c] for q in range(4) for c in range(len(A))), 'K refines C')
    print('\naxis elements w1w2w3 by corner action q = w3, wing parity and cost:')
    for q in range(4):
        for p in range(2):
            names = [' '.join(''.join(map(str, w)) for w in AX if (w[2], parity[w], cost[w]) == (q, p, c)) or '-'
                     for c in range(1, len(A))]
            print(f'  q={q} {("even", "odd ")[p]}: ' + '; '.join(f'cost {c}: {x}' for c, x in enumerate(names, 1)))
    print('\ncornerWingNum[q][parity][cost 1..3]')
    print('        TRUE wing parity w1+w2          "every layer odd" w1+w2+w3 (for comparison)')
    for q in range(4):
        print(f'  q={q}   even {K[q][0][1:]}  odd {K[q][1][1:]}   even {brief[q][0][1:]}  odd {brief[q][1][1:]}')
    n_odd = sum(parity.values())
    print(f'  total: {63 - n_odd} even, {n_odd} odd', flush=True)

    # 2. corner group, symmetry, checks
    T = turn_tables()
    start = 0
    check_group(T, start)
    sym = cyclic_symmetry(T, start)
    perms = list(permutations(range(7)))
    sgn = [perm_parity(p) for p in perms]
    check(all(sgn[T[ax][1][s] // 729] == 1 - sgn[s // 729] for ax in range(3) for s in range(NC)),
          'a face quarter turn is odd on corners')
    check(all(brief[q][p] == K[q][p ^ (q & 1)] for q in range(4) for p in range(2)), 'conventions differ by q mod 2')
    print('\nchecks:')
    print(f'  corner group: {NC} states, 2x2x2 half-turn diameter 11; 3-fold axis symmetry verified on all states')
    print('  convention w1+w2+w3 = wing parity + corner parity: it renames classes, all minima are identical')
    ctx = mp.get_context('fork')
    log = lambda name: type('Log', (), {'__name__': name, '__call__': lambda _, m: print(m, file=sys.stderr, flush=True)})()
    waitS = in_background(ctx, ball_vectors, signed(K, 1), lengths, T, start, sym, log('S'))
    waitD = in_background(ctx, ball_vectors, signed(K, -1), lengths, T, start, sym, log('D'))
    waitC = in_background(ctx, small_checks, K, brief, sgn, cost, Q, T, start, sym)
    print(waitC(), flush=True)

    # 3. the bound
    D, S = waitD(), waitS()
    for L in lengths:
        report(L, S.pop(L), D.pop(L), perms)


if __name__ == '__main__':
    main(sys.argv[1:])
