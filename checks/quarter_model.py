"""Second, independent count for single-slice quarter turns (SSTM-q), and checks on the cube itself.

The geometry is that of paper/checks/cube.py (the 96 places of the paper).  Words are extended on the right, the
syllable costs come from a breadth-first search, and the counts are computed modulo three primes just below 2^57
and recovered with the Chinese remainder theorem (uint64: 63 * 2^57 < 2^63).

usage: quarter_model.py PATH_OF_paper/checks {checks | prime I OUT | combine OUT}
"""
import sys, itertools, time
from math import prod
sys.dont_write_bytecode = True
sys.path.insert(0, sys.argv[1])
import numpy as np
import cube
from cube import PLACES, INDEX, F, N, NC

def is_prime(n):
    d, r = n - 1, 0
    while d % 2 == 0: d //= 2; r += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        x = pow(a, d, n)
        if x in (1, n - 1): continue
        for _ in range(r - 1):
            x = x * x % n
            if x == n - 1: break
        else: return False
    return True

PRIMES, n = [], 2**57
while len(PRIMES) < 3:
    n -= 1
    if is_prime(n): PRIMES.append(n)
DEPTHS = (36, 37, 38)

def syllable_costs():
    """distance from 0 in (Z/4)^3 with the quarter turns of single layers, modulo rotations of the whole cube"""
    moves = set()
    for l in range(4):
        for t in (1, 3):
            v = [t if k == l else 0 for k in range(4)]
            moves.add(tuple((v[k] - v[0]) % 4 for k in (1, 2, 3)))
    assert len(moves) == 8
    cost, frontier = {(0, 0, 0): 0}, [(0, 0, 0)]
    while frontier:
        new = []
        for v in frontier:
            for g in moves:
                w = tuple((x + y) % 4 for x, y in zip(v, g))
                if w not in cost: cost[w] = cost[v] + 1; new.append(w)
        frontier = new
    assert len(cost) == 64
    return cost

COST = syllable_costs()
TOP = max(COST.values())
A = [[sum(1 for v, c in COST.items() if c == k and k and v[2] == q) for k in range(TOP + 1)] for q in range(4)]
AXIS = [sum(A[q][c] for q in range(4)) for c in range(TOP + 1)]

def spheres(d):
    e = [0] * (d + 1)
    for m in range(1, d + 1):
        e[m] = (AXIS[m] if m <= TOP else 0) + 2 * sum(AXIS[c] * e[m - c] for c in range(1, TOP + 1) if m - c >= 1)
    return [1] + [3 * x for x in e[1:]]

def tables():
    return [(y[:, None] * 729 + t).ravel() for y, t in cube.corner_tables()]

def recurrence(p, dmax, keep):
    """{m: number of words of cost <= m with the parity of m, for every corner state, modulo p}"""
    T = tables()
    back = []
    for t in T:                                          # state s gamma_a^-q
        inv = np.empty(NC, np.int32); inv[t] = np.arange(NC, dtype=np.int32)
        back.append([None, inv, inv[inv], inv[inv[inv]]])
    z = lambda: np.zeros(NC, np.uint64)
    P = [[z() for _ in range(3)] for _ in range(TOP)]
    for a in range(3): P[0][a][0] = 1
    cum, out = [z(), z()], {}
    cum[0][0] = 1
    buf, p_ = z(), np.uint64(p)
    for m in range(1, dmax + 1):
        E = []
        for a in range(3):
            e = z()
            for q in range(4):
                buf[:] = 0
                for c in range(1, TOP + 1):
                    if A[q][c]: buf += np.uint64(A[q][c]) * P[c - 1][a]
                e += buf if q == 0 else buf[back[a][q]]
            e %= p_
            E.append(e)
        P = [P[-1]] + P[:-1]
        s = (E[0] + E[1] + E[2]) % p_
        for a in range(3): P[0][a] = (s + p_ - E[a]) % p_
        cum[m & 1] = (cum[m & 1] + s) % p_
        if m in keep: out[m] = cum[m & 1].copy()
    return out

def perm_sign(p):
    p, s, seen = list(p), 1, set()
    for i in range(len(p)):
        j, n = i, 0
        while j not in seen: seen.add(j); j = p[j]; n += 1
        if n and n % 2 == 0: s = -s
    return s

def checks():
    print("syllables by corner action q and cost 1..%d: %s   axis polynomial %s" % (TOP, [r[1:] for r in A], AXIS[1:]))
    # ---- signs of the 12 layer turns and of the 64 syllables on the pieces of the cube
    pieces = {k: sorted({cube.piece(q) for q in PLACES if cube.kind(q) == k}) for k in ("corner",)}
    wing_place = [q for q in PLACES if cube.kind(q) == "wing"]
    orbit = {wing_place[0]}                               # one of the two classes of wing stickers = the 24 wings
    while True:
        new = {cube.turn(q, a, l) for q in orbit for a in range(3) for l in range(4)} | orbit
        if new == orbit: break
        orbit = new
    wings = sorted(orbit); assert len(wings) == 24
    corners = pieces["corner"]; assert len(corners) == 8
    ref = {c: next(q for q in PLACES if cube.piece(q) == c) for c in corners}
    turn = lambda a, l: np.array([INDEX[cube.turn(q, a, l)] for q in PLACES])
    R = {(a, l): turn(a, l) for a in range(3) for l in range(4)}
    corner_sign = lambda g: perm_sign([corners.index(cube.piece(PLACES[g[INDEX[ref[c]]]])) for c in corners])
    wing_index = {INDEX[w]: i for i, w in enumerate(wings)}
    wing_sign = lambda g: perm_sign([wing_index[g[INDEX[w]]] for w in wings])
    for l in range(4):
        got = {(corner_sign(R[a, l]), wing_sign(R[a, l])) for a in range(3)}
        print("  quarter turn of layer %d: (corner sign, wing sign) = %s" % (l, got))
        assert got == ({(-1, 1)} if l in (0, 3) else {(1, -1)})
    ident = np.arange(96)
    for a in range(3):
        o = ident
        for l in range(4): o = o[R[a, l]]
        assert corner_sign(o) == 1 and wing_sign(o) == 1
    syll = {}
    for a in range(3):
        for v, c in COST.items():
            g = ident
            for l, k in zip((1, 2, 3), v):
                for _ in range(k): g = g[R[a, l]]
            syll[a, v] = g
            assert corner_sign(g) * wing_sign(g) == (-1)**c
    print("  every syllable has corner sign * wing sign = (-1)^cost; whole-cube rotations have both signs +1")
    # ---- all words of cost <= 4, as permutations of the 96 places
    rank = np.zeros((7,) * 7, np.int64); rank[tuple(cube.PERMS.T)] = np.arange(5040)
    refs = [INDEX[cube.STICKERS[c][0]] for c in cube.FREE]
    y_of, t_of = np.full(96, -1), np.full(96, -1)
    for q, (c, t) in cube.WHERE.items():
        if c in cube.FREE: y_of[INDEX[q]] = cube.FREE.index(c); t_of[INDEX[q]] = t
    def index(g):
        im = g[:, refs]
        return rank[tuple(y_of[im].T)] * 729 + cube.twist_code(t_of[im])
    wing_cols = [INDEX[w] for w in wings]; wnum = np.full(96, -1); wnum[wing_cols] = np.arange(24)
    def wing_signs(g):
        w = wnum[g[:, wing_cols]]
        inv = np.zeros(len(w), np.int64)
        for i in range(24): inv += (w[:, i + 1:] < w[:, i:i + 1]).sum(1)
        return 1 - 2 * (inv % 2)
    psign = np.array([perm_sign(p) for p in cube.PERMS])
    DM = 4
    P = {(0, a): ident[None].astype(np.uint8) for a in range(3)}
    exact = {0: P[0, 0]}
    for m in range(1, DM + 1):
        E = {a: np.concatenate([P[m - c, a][:, syll[a, v]] for v, c in COST.items() if 1 <= c <= m]) for a in range(3)}
        for a in range(3): P[m, a] = np.concatenate([E[b] for b in range(3) if b != a])
        exact[m] = np.concatenate([E[a] for a in range(3)])
    S = spheres(40)
    rec = recurrence(PRIMES[0], DM, range(1, DM + 1))
    for m in range(1, DM + 1):
        idx = index(exact[m])
        assert len(idx) == S[m]
        assert (psign[idx // 729] * wing_signs(exact[m]) == (-1)**m).all()
        want = sum(np.bincount(index(exact[k]), minlength=NC) for k in range(m % 2, m + 1, 2))
        assert (want == rec[m].astype(np.int64)).all()
    print("  all %d words of cost <= %d applied to the 96 places: sign law and counts per corner state agree with the recurrence (%d corner states occur)"
          % (sum(S[:DM + 1]), DM, len(np.unique(np.concatenate([index(exact[m]) for m in range(DM + 1)])))))
    # ---- positions: breadth-first search with all 24 moves on colourings, modulo rotations
    faces = sorted({cube.face(q) for q in PLACES}); col0 = np.array([faces.index(cube.face(q)) for q in PLACES], np.uint8)
    moves = []
    for a in range(3):
        for l in range(4):
            for k in (1, 3):
                g = R[a, l] if k == 1 else R[a, l][R[a, l]][R[a, l]]
                if l == 0:                                 # bring the fixed corner back with the inverse rotation
                    o = ident
                    for j in range(4): o = o[R[a, j]]
                    o_inv = o[o][o] if k == 1 else o
                    g = o_inv[g]
                assert (g[[INDEX[q] for q in cube.STICKERS[cube.CORNERS[0]]]] == [INDEX[q] for q in cube.STICKERS[cube.CORNERS[0]]]).all()
                moves.append(np.argsort(g))                # (g s)(x) = s(g^-1 x)
    assert len(moves) == 24
    seen, front, sizes = {col0.tobytes()}, [col0], [1]
    for d in range(1, 5):
        X = np.array(front); new = []
        for g in moves:
            for row in X[:, g]:
                b = row.tobytes()
                if b not in seen: seen.add(b); new.append(row)
        front = new; sizes.append(len(new))
    print("  positions at distance 0..4 with 24 moves:", sizes, "  words of cost 0..4:", S[:5])
    # ---- plain counts
    T = [sum(S[:d + 1]) for d in range(41)]; par = [sum(S[d % 2:d + 1:2]) for d in range(41)]
    for d in (35, 36, 37): print("  d=%d: T_d/N = %.4f    words with the parity of d / (N/2) = %.4f" % (d, T[d] / N, 2 * par[d] / N))

def one_prime(i, out):
    t = time.time(); res = recurrence(PRIMES[i], max(DEPTHS), DEPTHS)
    for d, w in res.items(): np.save("%s/res_%d_%d.npy" % (out, i, d), w)
    print("prime", PRIMES[i], "done in %.0f s" % (time.time() - t))

def combine(out):
    M = prod(PRIMES); unit = [M // p * pow(M // p, -1, p) for p in PRIMES]
    S = spheres(max(DEPTHS))
    for d in DEPTHS:
        r = [np.load("%s/res_%d_%d.npy" % (out, i, d)) for i in range(3)]
        _, first, which, count = np.unique(r[0], return_index=True, return_inverse=True, return_counts=True)
        for x in r: assert (x[first][which] == x).all()   # the first residue determines the others
        W = [sum(int(x[k]) * u for x, u in zip(r, unit)) % M for k in first]
        assert sum(w * int(c) for w, c in zip(W, count)) == sum(S[d % 2:d + 1:2])
        lo = min(W); k = W.index(lo); st = np.flatnonzero(which == k)
        print("\nwords of %s cost <= %d" % ("odd" if d % 2 else "even", d))
        print("  total %d (= scalar recurrence)" % sum(S[d % 2:d + 1:2]))
        print("  minimum %d  at %d states" % (lo, count[k]))
        print("  F/2     %d  ratio %.6f" % (F // 2, lo / (F // 2)))
        low = [(w, int(c)) for w, c in zip(W, count) if w < F // 2]
        print("  states below F/2: %d   sum of F/2 - W: %d = %.4f %% of all positions   different values: %d"
              % (sum(c for _, c in low), sum((F // 2 - w) * c for w, c in low), 100 * sum((F // 2 - w) * c for w, c in low) / N, len(W)))
        y, t = cube.PERMS[st[0] // 729], cube.TWISTS[st[0] % 729]
        print("  first least-hit state: corners go to %s, twists %s" % (y + 1, t))

if sys.argv[2] == "checks": checks()
elif sys.argv[2] == "prime": one_prime(int(sys.argv[3]), sys.argv[4])
else: combine(sys.argv[3])
