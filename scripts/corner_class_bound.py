#!/usr/bin/env python3
"""BTM >= 30 for the 4x4x4 by counting per corner class (exact integers).

Positions (DBL corner fixed) split into Q = 7!*3^6 corner classes, each holding exactly N/Q positions
(corners are independent of wings and centres).  Every position within d BTM moves is the image of a
canonical (axis-syllable) sequence of cost <= d, and that sequence has the same corner state.  So
    #(positions in class c within d) <= W_d(c) := #canonical sequences of cost <= d with corner state c.
If W_d(c) < N/Q for some c, some position in class c needs more than d moves.

The corner action of an axis element v in Z4^4/diag (normalised v[0]=0) depends only on v[3] (the face
layer opposite DBL); inner slices fix every corner.  So W_d is a DP over the 3,674,160-state corner group.
Exact arithmetic: run the DP modulo three primes near 2^58 and recombine by CRT (each count is < the total
number of sequences, ~1.1e46 < product of primes ~2.4e52).

Usage:  python3 corner_class_bound.py [D=29] [METRIC=BTM]   (SSTM/OBTM also accepted; ~3.5 min, ~1.5 GB)
"""
import sys; sys.dont_write_bytecode = True
import numpy as np
from collections import defaultdict, Counter
from math import factorial
from gen4 import axis_element
from count_bounds import moves, N4, spheres, axis_poly

D = int(sys.argv[1]) if len(sys.argv) > 1 else 29
MET = sys.argv[2] if len(sys.argv) > 2 else 'BTM'
norm = lambda v: tuple((a - v[0]) % 4 for a in v)

# --- axis group Z4^4/diag with BTM costs --------------------------------------------------------------
mv = {norm(v) for v in moves(4, MET)} - {(0,) * 4}
cost = {(0,) * 4: 0}; fr = [(0,) * 4]
while fr:
    nx = []
    for v in fr:
        for m in mv:
            w = norm(tuple(a + b for a, b in zip(v, m)))
            if w not in cost: cost[w] = cost[v] + 1; nx.append(w)
    fr = nx
del cost[(0,) * 4]
ncnt = defaultdict(int)                      # (cost, face-layer turn t) -> number of axis elements
for v, c in cost.items(): ncnt[c, v[3]] += 1
print("metric", MET); print("axis elements by (cost, face turn):", dict(sorted(ncnt.items())))
for ax in range(3):                          # corner action depends only on v[3], and is g^t
    g = axis_element(ax, (0, 0, 0, 1))[0]; p = list(range(24))
    for t in (1, 2, 3):
        p = [g[p[i]] for i in range(24)]; assert p == axis_element(ax, (0, 0, 0, t))[0]
    for v in cost: assert axis_element(ax, v)[0] == axis_element(ax, (0, 0, 0, v[3]))[0]

# --- corner group: states = arrangement of the 24 corner stickers ------------------------------------
gens = [axis_element(ax, (0, 0, 0, 1))[0] for ax in range(3)]
def act(s, d):
    o = bytearray(24)
    for i in range(24): o[d[i]] = s[i]
    return bytes(o)
idx = {bytes(range(24)): 0}; states = [bytes(range(24))]; nxt = [[], [], []]; q = 0
while q < len(states):
    s = states[q]; q += 1
    for a in range(3):
        o = act(s, gens[a])
        if o not in idx: idx[o] = len(states); states.append(o)
        nxt[a].append(idx[o])
Q = len(states); assert Q == factorial(7) * 3**6 and N4 % Q == 0
CAP = N4 // Q
P = [[np.arange(Q)] for _ in range(3)]
for a in range(3):
    g = np.array(nxt[a])
    for t in (1, 2, 3): P[a].append(g[P[a][-1]])

# HTM distance in the corner group (2x2x2 half-turn metric) -- known distribution as a model check
dist = np.full(Q, -1); dist[0] = 0; fr = np.array([0]); k = 0
while len(fr):
    k += 1
    y = np.unique(np.concatenate([P[a][t][fr] for a in range(3) for t in (1, 2, 3)])); y = y[dist[y] < 0]
    dist[y] = k; fr = y
hist = np.bincount(dist).tolist(); print("2x2 HTM distance distribution:", hist)
assert hist == [1, 9, 54, 321, 1847, 9992, 50136, 227536, 870072, 1887748, 623800, 2644]

# --- DP modulo p ----------------------------------------------------------------------------------------
def isprime(n):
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
PR = [p for p in range((1 << 58) - 1, (1 << 58) - 400, -2) if isprime(p)][:3]

def dp(p, upto):
    """cum[s] = #canonical sequences of cost <= upto ending in corner state s (mod p).
    T[m]: cost exactly m; E[m][a]: cost m, last syllable on axis a."""
    T = {0: np.zeros(Q, np.int64)}; T[0][0] = 1; E = {0: [np.zeros(Q, np.int64)] * 3}; cum = T[0].copy()
    for m in range(1, upto + 1):
        cur = []
        for a in range(3):
            o = np.zeros(Q, np.int64)
            for c in (1, 2, 3):
                if m < c: continue
                src = (T[m - c] - E[m - c][a]) % p      # sequences not ending on axis a
                for t in range(4):
                    k = ncnt.get((c, t), 0)
                    if k: o[P[a][t]] = (o[P[a][t]] + k * src) % p   # P[a][t] is a permutation
            cur.append(o)
        T[m] = (cur[0] + cur[1] + cur[2]) % p; E[m] = cur; cum = (cum + T[m]) % p
        T.pop(m - 3, None); E.pop(m - 3, None)
    return cum

# brute-force cross-check at cost <= 4 with the FULL 4x4 axis-element tables
EL = [(ax, c, axis_element(ax, v)[0]) for ax in range(3) for v, c in cost.items()]
bf = Counter()
def rec(s, last, budget):
    bf[s] += 1
    for ax, c, d in EL:
        if ax != last and c <= budget: rec(act(s, d), ax, budget - c)
rec(bytes(range(24)), -1, 4)
small = dp(PR[0], 4)
assert all(int(small[idx[s]]) == c for s, c in bf.items()) and int(small.astype(object).sum()) == sum(bf.values())
print(f"brute force (cost<=4): {sum(bf.values())} sequences over {len(bf)} corner states agree with the DP")

cums = [dp(p, D) for p in PR]
TOT = sum(spheres(axis_poly(4, MET), D)[:D + 1])
for p, c in zip(PR, cums): assert c.astype(object).sum() % p == TOT % p
M = PR[0] * PR[1] * PR[2]; assert TOT < M
def exact(i):
    x = 0
    for p, c in zip(PR, cums):
        Mi = M // p; x += int(c[i]) * Mi * pow(Mi, -1, p)
    return x % M
# exact values for the 2644 distance-11 classes, plus the overall float picture
far = np.nonzero(dist == 11)[0]
vals = {int(i): exact(int(i)) for i in far}
imin = min(vals, key=vals.get); W = vals[imin]
print(f"\nD = {D}: total canonical sequences = {TOT}  (= {TOT / N4:.6f} N)")
print(f"positions per corner class N/Q = {CAP}")
print(f"min over the 2644 corner classes at 2x2 distance 11: W = {W}")
print(f"   class index {imin}, W/(N/Q) = {W / CAP:.10f}  ->  {'PROVES' if W < CAP else 'does not prove'} {MET} >= {D + 1}")
print(f"   distance-11 classes with W < N/Q: {sum(v < CAP for v in vals.values())} of {len(vals)}")
# exact counts for every class (CRT on object arrays), summarised by 2x2 distance
allx = sum(c.astype(object) * ((M // p) * pow(M // p, -1, p)) for p, c in zip(PR, cums)) % M
assert int(allx[imin]) == W and sum(allx) == TOT
print(f"classes with W < N/Q at D = {D}: {sum(1 for x in allx if x < CAP)} of {Q}")
for k in range(len(hist)):
    xs = allx[dist == k]; lo, hi = min(xs), max(xs)
    print(f"  2x2 distance {k:2d}: {hist[k]:7d} classes  W/(N/Q) in [{lo / CAP:9.4f}, {hi / CAP:9.4f}]  deficient {sum(1 for x in xs if x < CAP)}")
