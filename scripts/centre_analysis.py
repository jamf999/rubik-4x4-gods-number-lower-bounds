#!/usr/bin/env python3
"""Can centre structure sharpen the 4x4x4 block-turn (BTM) counting bound?  Standard library only.

  centre_analysis.py              parts 1-4: cycle structure, centre quotients, cross-layer totals (under a minute)
  centre_analysis.py 1 4          just those parts (independent of each other)
  centre_analysis.py sign         corners x wing sign
  centre_analysis.py pair         centres only: location set of two opposite colours (735471 classes)
  centre_analysis.py joint [i..]  corners x colour at centre location i (default 0; each takes minutes and 5 GB; types: 0 1 3 7 9 17)
  centre_analysis.py sample [M]   M million random words ending on the worst corner state (default 20, about 3 minutes)
The last four compile the C++ below with `c++`.  They use floating point: evidence, not proof-strength counts.

Method being tested.  Every position within L moves is the end of a canonical word of cost <= L.  Split positions
into classes; if some class has fewer words than positions, a position there needs more than L moves.  Write
    ratio(class) = (words of cost <= L ending in the class) / (positions in the class).
At L = 30 the average ratio is about 59, and the worst corner class has ratio about 17.8.  Proving BTM >= 31 this
way needs a class with ratio < 1.

Classes must be functions of the POSITION.  Same-colour centres are indistinguishable, so "where did centre piece #5
go" is not one.  Two things are: the colour at a location, and the set of locations showing a colour.  Word reversal
turns the first into a walk: the number of words putting colour f at location i equals the number of words whose
inverse carries i into face f, and inversion preserves cost.

Geometry is copied from lean/gen_lean.py (not imported: importing that file rewrites Data.lean).
"""
import os, random, subprocess, sys, tempfile, time
from array import array
from collections import Counter
from itertools import combinations, permutations, product
from math import comb, factorial, gcd

NC = 5040 * 729
N4 = factorial(7) * 3**6 * factorial(24)**2 // factorial(4)**6
AXPOLY = [18, 43, 2]                       # BTM axis polynomial, proved in lean/GodsNumber
DEPTH = 30


def check(ok, what):
    if not ok:
        raise SystemExit('CHECK FAILED: ' + what)


# ------------------------------------------------------------------ sticker model (as in gen_lean.py)
def rot(p, a):
    p = list(p); b, c = (a + 1) % 3, (a + 2) % 3
    p[b], p[c] = 5 - p[c], p[b]
    return tuple(p)


def lay(p, a):
    return min(max(p[a], 1), 4) - 1


CELLS = [tuple(x) for a in range(3) for s in (0, 5) for u in range(1, 5) for v in range(1, 5)
         for x in [[s if i == a else u if i == (a + 1) % 3 else v for i in range(3)]]]
outer = lambda p: sum(lay(p, a) in (0, 3) for a in range(3))
CORNERS = sorted(p for p in CELLS if outer(p) == 3)
CENTRES = sorted(p for p in CELLS if outer(p) == 1)
WINGS = [next(p for p in CELLS if outer(p) == 2)]           # one sticker per wing piece: an orbit of 24
for _p in WINGS:
    for _a in range(3):
        for _l in range(4):
            _q = rot(_p, _a) if lay(_p, _a) == _l else _p
            if _q not in WINGS:
                WINGS.append(_q)
WINGS.sort()
check(len(CORNERS) == len(WINGS) == len(CENTRES) == 24, 'three classes of 24')
face = lambda p: next(2 * a + (p[a] == 5) for a in range(3) if p[a] in (0, 5))
CFACE = [face(p) for p in CENTRES]
FACES = [tuple(i for i in range(24) if CFACE[i] == f) for f in range(6)]
FNAME = ['x-', 'x+', 'y-', 'y+', 'z-', 'z+']                # x-, y-, z- are the faces holding the fixed corner


def action(cls, a, v):
    """permutation of the class: layer l of axis a turned v[l] quarter turns; i goes to result[i]"""
    ix = {p: i for i, p in enumerate(cls)}
    out = []
    for p in cls:
        q = p
        for _ in range(v[lay(p, a)]):
            q = rot(q, a)
        out.append(ix[q])
    return tuple(out)


def cycle_type(perm):
    seen, out = set(), Counter()
    for i in range(len(perm)):
        n = 0
        while i not in seen:
            seen.add(i); i = perm[i]; n += 1
        if n:
            out[n] += 1
    return out


def show(ct):
    return ' '.join(f'{n}^{k}' for n, k in sorted(ct.items(), reverse=True))


def btm_costs():
    """cost of each (w1, w2, w3) in Z4^3 = Z4^4/diagonal, layer 0 held still"""
    norm = lambda v: tuple((x - v[0]) % 4 for x in v[1:])
    moves = {norm([q if i <= l <= j else 0 for l in range(4)])
             for i in range(4) for j in range(i, 4) if (i, j) != (0, 3) for q in (1, 2, 3)}
    cost, front = {(0, 0, 0): 0}, [(0, 0, 0)]
    while front:
        nxt = []
        for v in front:
            for m in moves:
                w = tuple((x + y) % 4 for x, y in zip(v, m))
                if w not in cost:
                    cost[w] = cost[v] + 1; nxt.append(w)
        front = nxt
    del cost[(0, 0, 0)]
    check([sum(c == k for c in cost.values()) for k in (1, 2, 3)] == AXPOLY and len(cost) == 63, 'axis polynomial')
    return cost


COST = btm_costs()
CEN = {(a, w): action(CENTRES, a, (0,) + w) for a in range(3) for w in COST}
WNG = {(a, w): action(WINGS, a, (0,) + w) for a in range(3) for w in COST}
COR = {(a, w): action(CORNERS, a, (0,) + w) for a in range(3) for w in COST}
INNER = [w for w in sorted(COST) if w[2] == 0]              # the 15 corner-fixing elements of one axis
odd = lambda perm: sum(perm[i] > perm[j] for i in range(len(perm)) for j in range(i + 1, len(perm))) % 2


def word_total(L):
    E = [0] * (L + 1)
    for n in range(1, L + 1):
        E[n] = (AXPOLY[n - 1] if n <= 3 else 0) + 2 * sum(AXPOLY[c - 1] * E[n - c] for c in range(1, min(3, n - 1) + 1))
    return 1 + 3 * sum(E)


# ------------------------------------------------------------------ parts 1 and 2
def part1():
    print('PART 1.  The 15 corner-fixing elements (w1, w2, 0) of one axis')
    for (a, w), p in COR.items():
        check((w[2] == 0) == (p == tuple(range(24))), 'corners are fixed exactly when w3 = 0')
    print('  w         cost   centres: moved fixed  cycles         wings: moved fixed  cycles        wing parity')
    for w in INNER:
        rows = []
        for a in range(3):
            c, g = CEN[a, w], WNG[a, w]
            check(all(lay(CENTRES[i], a) in (1, 2) for i in range(24) if c[i] != i), 'only inner layers move')
            rows.append((sum(c[i] != i for i in range(24)), show(cycle_type(c)),
                         sum(g[i] != i for i in range(24)), show(cycle_type(g)), odd(g)))
        check(rows[0] == rows[1] == rows[2], 'the three axes agree')
        mc, sc, mg, sg, par = rows[0]
        check(par == (w[0] + w[1]) % 2, 'wing parity = w1 + w2 mod 2')
        print(f'  {w}    {COST[w]}           {mc:3d}   {24 - mc:3d}   {sc:14s}        {mg:2d}   {24 - mg:3d}   {sg:12s}   '
              f'{"odd" if par else "even"}')
    n = sum(lay(p, 0) == 1 for p in CENTRES), sum(lay(p, 0) == 1 for p in WINGS)
    print(f'  Each inner layer holds {n[0]} centres and {n[1]} wing pieces ({2 * n[1]} wing stickers).')
    print('  The 8 centres on the two faces perpendicular to the axis never move.  None of the 15 is centre-invisible.')
    changed = {sum(CFACE[p[i]] != CFACE[i] for i in range(24)) for (a, w), p in CEN.items() if w[2] == 0
               for p in [p]}
    print(f'  Every centre that moves changes face, so all 15 also change the colouring (stickers changed: {sorted(changed)}).')
    check(all(CFACE[p[i]] != CFACE[i] for (a, w), p in CEN.items() if w[2] == 0 for i in range(24) if p[i] != i),
          'moved centres change face')


def part2():
    print('\nPART 2.  Face assignment')
    full = factorial(24) // factorial(4)**6
    print(f'  Colourings of the 24 centres: {full} = {full:.3e}.  With corners: {full * NC:.3e} classes.')
    print('  Where each element sends the 4 centres of each face (rows w, axis x; faces ' + ' '.join(FNAME) + '):')
    for w in [w for w in sorted(COST) if w in INNER or w in ((0, 0, 1), (0, 0, 2), (1, 1, 1))]:
        p = CEN[0, w]
        cells = []
        for f in range(6):
            c = Counter(FNAME[CFACE[p[i]]] for i in FACES[f])
            cells.append('+'.join(f'{k}{g}' for g, k in sorted(c.items())))
        print(f'    {w}  ' + ' | '.join(f'{c:11s}' for c in cells))
    bad = sum(any(len({CFACE[p[i]] for i in FACES[f]}) > 1 for f in range(6)) for p in CEN.values())
    print(f'  "Which face is it on" is NOT closed under moves: {bad} of 189 elements send centres of one face to')
    print('  different faces.  A walk must carry the location (24 states); the face is only read off at the end.')


# ------------------------------------------------------------------ counting DP on a small quotient
def quotient_dp(step, start, depth):
    """cum[L][x] = words of cost <= L from start to x, exact.  step(state, perm) -> state"""
    index, states = {start: 0}, [start]
    images = {k: [] for k in CEN}
    for s in states:                                        # states grows while it is scanned
        for k, p in CEN.items():
            t = step(s, p)
            if t not in index:
                index[t] = len(states); states.append(t)
            images[k].append(index[t])
    n = len(states)
    # value at x comes from the preimage, i.e. from the image under the inverse element (same cost)
    pull = {(a, w): images[a, tuple(-x % 4 for x in w)] for a, w in CEN}
    delta = [0] * n; delta[0] = 1
    before, cum, out = {0: (delta,) * 3}, delta, [delta]
    for m in range(1, depth + 1):
        W = []
        for a in range(3):
            acc = [0] * n
            for w, c in COST.items():
                if c <= m:
                    acc = list(map(int.__add__, acc, map(before[m - c][a].__getitem__, pull[a, w])))
            W.append(acc)
        X, Y, Z = W
        before[m] = ([y + z for y, z in zip(Y, Z)], [x + z for x, z in zip(X, Z)], [x + y for x, y in zip(X, Y)])
        before.pop(m - 3, None)
        cum = [c + x + r for c, x, r in zip(cum, X, before[m][0])]
        check(sum(cum) == word_total(m), 'word total')
        out.append(cum)
    return states, images, out


def brute_check(depth=3):
    """walk every canonical word with full centre permutations; compare with the DP for one colour's location set"""
    hist, start = Counter(), FACES[1]
    def rec(s, last, left):
        hist[s] += 1
        for (a, w), p in CEN.items():
            if a != last and COST[w] <= left:
                rec(tuple(sorted(p[i] for i in s)), a, left - COST[w])
    rec(start, -1, depth)
    return hist


def readout(states, counts, label):
    """merge walk states by label; return {label: (words, number of states)}"""
    acc = {}
    for s, x in zip(states, counts):
        k = label(s); w, n = acc.get(k, (0, 0)); acc[k] = (w + x, n + 1)
    return acc


def invisible(states, images):
    """per-axis average, minimum and maximum over states of how many of the 15 inner elements fix the state;
    and how many inner elements fix every state"""
    n = len(states)
    per_state = [0] * n; glob = 0
    for (a, w) in CEN:
        if w[2] == 0:
            fixed = [i == j for i, j in enumerate(images[a, w])]
            glob += all(fixed)
            per_state = [x + y for x, y in zip(per_state, fixed)]
    return glob, sum(per_state) / n, min(per_state), max(per_state)


def symmetric_reps(k):
    """k-sets of centre locations up to the 6 symmetries that keep the fixed corner in place (coordinate permutations)"""
    ix = {p: i for i, p in enumerate(CENTRES)}
    maps = [[ix[tuple(p[j] for j in q)] for p in CENTRES] for q in permutations(range(3))]
    return [s for s in combinations(range(24), k) if s == min(tuple(sorted(m[i] for i in s)) for m in maps)]


def part3():
    print(f'\nPART 3.  Small centre quotients, exact word counts up to L = {DEPTH}')
    tot = [word_total(L) for L in range(DEPTH + 1)]
    print(f'  Average ratio at L = 29: {tot[29] / N4:.4f};  at L = 30: {tot[30] / N4:.3f}')
    print('  density = ratio(class) / average ratio.  1 = no gain.  Centres alone would need a density below'
          f' {N4 / tot[30]:.4f} at L = 30.')
    tup = lambda s, p: tuple(p[i] for i in s)
    sset = lambda s, p: tuple(sorted(p[i] for i in s))
    faces_of = lambda s: tuple(CFACE[i] for i in s)
    rows, curves = [], {}

    def run(name, step, starts, label):
        """worst class at each depth over all starts"""
        worst, inv, size, classes = [9.0] * (DEPTH + 1), None, 0, 0
        for st in starts:
            states, images, cum = quotient_dp(step, st, DEPTH)
            size = len(states)
            if inv is None:
                inv = invisible(states, images)
            for L in range(DEPTH + 1):
                acc = readout(states, cum[L], label); classes = len(acc)
                worst[L] = min(worst[L], min(w * size / (n * tot[L]) for w, n in acc.values()))
        rows.append((name, size, classes, inv, worst)); curves[name] = worst

    run('colour at 1 location', tup, symmetric_reps(1), faces_of)
    run('colours at 2 locations', tup, symmetric_reps(2), faces_of)
    run('colours at 3 (same face)', tup, [FACES[0][:3], FACES[0][1:], FACES[1][:3], FACES[1][1:]], faces_of)
    run('location set of 1 colour', sset, [FACES[0], FACES[1]], lambda s: s)

    hist = brute_check()
    states, _, cum = quotient_dp(sset, FACES[1], 3)
    check(dict(hist) == {s: x for s, x in zip(states, cum[3]) if x}, 'brute force agrees with the DP')
    print(f'  Check: all {sum(hist.values())} canonical words of cost <= 3, walked one by one, match the DP.')

    print('\n  quotient                    walk states  classes   x corners (walk)   inner elements (of 45, 3 axes) invisible')
    print('                                                                        in every state   per state: mean (min-max)')
    for name, size, classes, (g, mean, lo, hi), _ in rows:
        print(f'  {name:26s}  {size:9d}  {classes:7d}      {size * NC:9.2e}            {g}               {mean:5.2f} ({lo}-{hi})')
    n8, nall = comb(24, 8), factorial(24) // factorial(4)**6
    for name, size in (('location set, colour pair', n8), ('locations of 2 colours', comb(24, 4) * comb(20, 4)),
                       ('full colouring', nall)):
        print(f'  {name:26s}  {size:9.3g}  {size:7.3g}      {size * NC:9.2e}            0               not enumerated')
    print('  (Corners alone: all 45 are invisible in every state.)')

    print('\n  Worst class: 1 - density, by depth')
    Ls = (4, 6, 8, 10, 12, 15, 20, 25, 30)
    print('  ' + ' ' * 26 + ''.join(f'{"L=" + str(L):>10s}' for L in Ls))
    for name, _, _, _, worst in rows:
        print(f'  {name:26s}' + ''.join(f'{1 - worst[L]:10.1e}' for L in Ls))
    print('  (values near 1e-16 are the rounding of the final division; the counts themselves are exact integers)')


# ------------------------------------------------------------------ part 4
def compose(p, q):
    return tuple(p[i] for i in q)                            # p after q


def part4():
    print('\nPART 4.  Cross-layer rotation totals')
    print('  To be usable, "total rotation of layer l about axis a, mod 4" must depend on the position only: any word')
    print('  that returns to solved must have total 0.  Test: take a word, let n be its order on ALL labelled pieces;')
    print('  the word repeated n times is the identity but has totals n * (its totals).')
    quarter = [(a, l) for a in range(3) for l in range(3)]    # w1, w2, w3 quarter turns of each axis
    unit = lambda l: tuple(int(i == l) for i in range(3))
    G = {(a, l): (COR[a, unit(l)], WNG[a, unit(l)], CEN[a, unit(l)]) for a, l in quarter}
    ident = tuple(range(24))
    rng = random.Random(1)
    group, gens, example = {(0,) * 9}, 0, None
    for _ in range(600):
        word = [rng.choice(quarter) for _ in range(rng.randint(2, 5))]
        g, e = (ident,) * 3, [0] * 9
        for a, l in word:
            g = tuple(compose(x, y) for x, y in zip(G[a, l], g)); e[3 * a + l] += 1
        n = 1
        for x in g:
            for c in cycle_type(x):
                n = n * c // gcd(n, c)
        h = (ident,) * 3
        for _ in range(n):
            h = tuple(compose(x, y) for x, y in zip(g, h))
        check(h == (ident,) * 3, 'word^order is the identity')
        r = tuple(n * x % 4 for x in e)
        if any(r[3 * a + l] for a in range(3) for l in (0, 1)) and (example is None or len(word) < len(example[0])):
            example = (word, n, r)
        if r not in group:
            gens += 1
            mult = [tuple(k * x % 4 for x in r) for k in range(4)]
            group = {tuple((x + y) % 4 for x, y in zip(u, v)) for u in group for v in mult}
    word, n, r = example
    print('  Example: (' + ' '.join(f'{"xyz"[a]}{l + 1}' for a, l in word) + f')^{n} = identity, '
          f'yet its totals mod 4 are { {"xyz"[i // 3] + str(i % 3 + 1): x for i, x in enumerate(r) if x} }')
    signs = lambda e: ((e[2] + e[5] + e[8]) % 2, sum(e[3 * a + l] for a in range(3) for l in (0, 1)) % 2)
    check(all(signs(r) == (0, 0) for r in group), 'identities have even corner and wing totals')
    check(all(odd(G[a, l][0]) == (l == 2) and odd(G[a, l][1]) == (l < 2) for a, l in quarter), 'layer parities')
    inner = {(r[0], r[1], r[3], r[4], r[6], r[7]) for r in group}
    print(f'  Totals of such identities generate {len(group)} of the 4^9 = {4**9} vectors, so at most '
          f'{4**9 // len(group)} classes survive;')
    print('  corner sign and wing sign are real and give exactly that many.  The six inner totals alone: '
          f'{4**6} -> {4**6 // len(inner)}.')
    check(4**9 // len(group) == 4 and 4**6 // len(inner) == 2, 'exactly corner sign x wing sign survives')
    print('  (Inner turns alone do keep their totals: slices of different axes move disjoint wings.  Outer turns break it.)')
    print('  So the 1024-state quotient and the 64-state parity quotient do not exist as functions of the position.')
    print('  What survives is ONE bit beyond the corners: the wing sign, i.e. parity of all inner quarter turns.')
    print('  It makes the odd elements visible: 8 of 15 per axis; the 7 with w1 + w2 even stay invisible.')
    check(sum((w[0] + w[1]) % 2 == 0 for w in INNER) == 7, '7 even inner elements')


# ------------------------------------------------------------------ corners x centres, C++
CPP = r'''
// argv: data file, start location (or -1 sampling, -2 wing sign), depth, samples (millions)
#include <algorithm>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <functional>
#include <random>
#include <thread>
#include <vector>
using namespace std;
static const int NC=3674160; static const double G=38.25, N4=7401196841564901869874093974498574336000000000.0;
static vector<int32_t> T[3][4]; static int face_[24], NE; struct El{int a,w3,c,odd,p[24],inv[24];}; static vector<El> E;
static void par(function<void(int,int,int)> f){int n=max(1u,thread::hardware_concurrency());vector<thread> t;
  for(int i=0;i<n;i++)t.emplace_back(f,i,(int)((long long)NC*i/n),(int)((long long)NC*(i+1)/n));for(auto&x:t)x.join();}
static void die(const char*m){fprintf(stderr,"%s\n",m);exit(1);}
static double choose_[25][25];
static int rank_(uint32_t b){double r=0;int k=0;for(int i=0;i<24;i++)if(b>>i&1){k++;r+=choose_[i][k];}return (int)r;}
static const int PB=735471;
// centres only: density of every 8-subset as the location set of the opposite colours 0 and 1 (words of cost <= L)
static vector<double> pairDensity(int L,bool talk){
  vector<uint32_t> st(PB); for(uint32_t b=0;b<(1u<<24);b++)if(__builtin_popcount(b)==8)st[rank_(b)]=b;
  uint32_t s0=0;for(int i=0;i<24;i++)if(face_[i]<2)s0|=1u<<i; int o=rank_(s0);
  int nt=max(1u,thread::hardware_concurrency()); vector<vector<int32_t>> pull(NE);
  auto run=[&](int n,function<void(int)> f){vector<thread> t;for(int i=0;i<nt;i++)t.emplace_back([&,i]{for(int j=i;j<n;j+=nt)f(j);});for(auto&x:t)x.join();};
  run(NE,[&](int e){pull[e].resize(PB);for(int s=0;s<PB;s++){uint32_t q=0;for(uint32_t b=st[s];b;b&=b-1)q|=1u<<E[e].inv[__builtin_ctz(b)];pull[e][s]=rank_(q);}});
  vector<vector<double>> B[4]; vector<double> cum(PB,0),D(PB); cum[o]=1; for(auto&b:B)b.assign(3,vector<double>(PB,0)); for(auto&x:B[0])x[o]=1;
  double tot=1;
  for(int m=1;m<=L;m++){vector<vector<double>> W(3,vector<double>(PB,0));
    run(3,[&](int a){for(int e=0;e<NE;e++)if(E[e].a==a&&E[e].c<=m){auto&x=B[(m-E[e].c)&3][a];double k=pow(G,-E[e].c);for(int s=0;s<PB;s++)W[a][s]+=k*x[pull[e][s]];}});
    for(int a=0;a<3;a++)for(int s=0;s<PB;s++)B[m&3][a][s]=W[(a+1)%3][s]+W[(a+2)%3][s];
    tot=0;double mn=1e99;int at=0;for(int s=0;s<PB;s++){cum[s]=cum[s]/G+W[0][s]+W[1][s]+W[2][s];tot+=cum[s];if(cum[s]<mn){mn=cum[s];at=s;}}
    if(m==L||(talk&&m%5==0)){double v=0;long lt=0;for(int s=0;s<PB;s++){D[s]=cum[s]/tot*PB;v+=(D[s]-1)*(D[s]-1);lt+=D[s]<0.5;}
      if(talk)printf("RESULT L %d words/N4 %.6g worst density %.5f (set %06x) best %.3f rms deviation %.4f classes with density < 0.5: %ld\n",m,tot*exp(m*log(G)-log(N4)),mn/tot*PB,st[at],D[o],sqrt(v/PB),lt);}
  }
  return D;}
int main(int c_,char**v){
  FILE*f=fopen(v[1],"rb"); int start=atoi(v[2]),L=atoi(v[3]); if(!f)die("no data");
  auto rd=[&](int32_t*p,size_t n){if(fread(p,4,n,f)!=n)die("short data");};
  for(int a=0;a<3;a++)for(int t=0;t<4;t++){T[a][t].resize(NC);rd(T[a][t].data(),NC);}
  rd(face_,24); rd(&NE,1); E.resize(NE); for(auto&e:E){rd(&e.a,1);rd(&e.w3,1);rd(&e.c,1);rd(&e.odd,1);rd(e.p,24);for(int i=0;i<24;i++)e.inv[e.p[i]]=i;}
  int64_t cnt[3][4]={},sg[3][4]={}; for(auto&e:E)if(e.a==0){cnt[e.c-1][e.w3]++;sg[e.c-1][e.w3]+=e.odd?-1:1;}
  for(int n=0;n<25;n++)for(int k=0;k<25;k++)choose_[n][k]=k==0?1:n==0?0:choose_[n-1][k-1]+choose_[n-1][k];
  if(start==-3){pairDensity(L,true);return 0;}
  if(start==-2){ // plain and wing-signed corner DP in double precision, level m divided by G^m
    vector<double> cum[2];
    for(int z=0;z<2;z++){auto&k=z?sg:cnt; vector<double> W[4][3]; for(auto&r:W)for(auto&x:r)x.assign(NC,0); cum[z].assign(NC,0); cum[z][0]=1;
      for(int m=1;m<=L;m++){par([&](int,int lo,int hi){for(int a=0;a<3;a++)for(int s=lo;s<hi;s++){double o=0;
          for(int c=1;c<=3&&c<=m;c++)for(int t=0;t<4;t++)if(k[c-1][t]){int q=T[a][(4-t)&3][s];
            o+=k[c-1][t]*pow(G,-c)*(m==c?(q==0):W[(m-c)&3][(a+1)%3][q]+W[(m-c)&3][(a+2)%3][q]);} W[m&3][a][s]=o;}});
        for(int s=0;s<NC;s++)cum[z][s]=cum[z][s]/G+W[m&3][0][s]+W[m&3][1][s]+W[m&3][2][s];}}
    double unit=exp(L*log(G)-log(N4)+log((double)NC)),b0=1e99,b1=1e99,rel=0;
    for(int s=0;s<NC;s++){double x=cum[0][s],y=fabs(cum[1][s]);b0=min(b0,x*unit);b1=min(b1,(x-y)*unit);rel=max(rel,y/x);}
    printf("RESULT L %d corners %.8f corners_x_wing_sign %.8f largest_imbalance %.3e\n",L,b0,b1,rel); return 0;}
  if(start>=0){
    const int D=24; size_t S=(size_t)NC*D;
    // group elements by (axis, cost, w3) into sparse 24x24 matrices
    struct Ent{int to,from;float k;}; vector<Ent> M[3][3][4];
    for(int a=0;a<3;a++)for(int c=0;c<3;c++)for(int t=0;t<4;t++){float m[24][24]={};
      for(auto&e:E)if(e.a==a&&e.c==c+1&&e.w3==t)for(int i=0;i<24;i++)m[e.p[i]][i]++;
      for(int i=0;i<24;i++)for(int j=0;j<24;j++)if(m[i][j])M[a][c][t].push_back({i,j,m[i][j]});}
    // W[cost mod 4][axis], every level m stored divided by G^m
    vector<float> W[4][3],cum(S,0); for(auto&r:W)for(auto&x:r)x.assign(S,0);
    cum[start]=1;
    for(int m=1;m<=L;m++){
      par([&](int,int lo,int hi){for(int a=0;a<3;a++){float*out=W[m&3][a].data();
        for(int s=lo;s<hi;s++){float o[24]={};
          for(int c=0;c<3&&c<m;c++){int pm=m-c-1; float sc=(float)pow(G,-(c+1));
            for(int t=0;t<4;t++){auto&mt=M[a][c][t]; if(mt.empty())continue; int q=T[a][(4-t)&3][s]; float in[24];
              if(pm==0){if(q!=0)continue; for(int i=0;i<24;i++)in[i]=i==start;}
              else{const float*x=&W[pm&3][(a+1)%3][(size_t)q*24],*y=&W[pm&3][(a+2)%3][(size_t)q*24];for(int i=0;i<24;i++)in[i]=x[i]+y[i];}
              for(auto&e:mt)o[e.to]+=sc*e.k*in[e.from];}}
          for(int i=0;i<24;i++)out[(size_t)s*24+i]=o[i];}}});
      par([&](int,int lo,int hi){for(size_t i=(size_t)lo*24;i<(size_t)hi*24;i++)cum[i]=(float)(cum[i]/G)+W[m&3][0][i]+W[m&3][1][i]+W[m&3][2][i];});
      if(m>=L-1){
        double unit=exp(m*log(G)-log(N4)+log((double)NC)); // words / (positions per corner state)
        double tot=0,best=1e99,cbest=1e99,cond=1e99; int bs=0,bf=0; long under=0;
        for(int s=0;s<NC;s++){double fc[6]={},t=0;for(int i=0;i<24;i++){fc[face_[i]]+=cum[(size_t)s*24+i];}
          for(double x:fc)t+=x; tot+=t; cbest=min(cbest,t*unit);
          for(int k=0;k<6;k++){double r=fc[k]*6*unit; under+=r<1; if(r<best){best=r;bs=s;bf=k;} cond=min(cond,fc[k]*6/t);}}
        printf("RESULT start %d L %d avg %.6f corner %.6f joint %.6f cond %.6f under1 %ld class %d face %d\n",start,m,tot*unit/NC,cbest,best,cond,under,bs,bf);}
    }
    return 0;}
  // ---------------- sampling: uniform words of cost <= L that end on the worst corner state
  long long NS=(long long)(atof(v[4])*1e6);
  vector<vector<float>> W(3*(L+1),vector<float>(NC,0));     // corner-only counts divided by G^m
  auto at=[&](int m,int a)->vector<float>&{return W[3*m+a];};
  auto bef=[&](int m,int a,int s)->double{return m==0?(s==0):(double)at(m,(a+1)%3)[s]+at(m,(a+2)%3)[s];};
  for(int m=1;m<=L;m++)par([&](int,int lo,int hi){for(int a=0;a<3;a++)for(int s=lo;s<hi;s++){double o=0;
      for(int c=1;c<=3&&c<=m;c++)for(int t=0;t<4;t++)if(cnt[c-1][t])o+=cnt[c-1][t]*pow(G,-c)*bef(m-c,a,T[a][(4-t)&3][s]);at(m,a)[s]=(float)o;}});
  int cs=0; double lowest=1e99; for(int s=0;s<NC;s++){double x=s==0?pow(G,-L):0;for(int m=1;m<=L;m++)for(int a=0;a<3;a++)x+=at(m,a)[s]*pow(G,m-L);if(x<lowest){lowest=x;cs=s;}}
  double unit=exp(L*log(G)-log(N4)+log((double)NC)); printf("RESULT worst corner state %d ratio %.6f\n",cs,lowest*unit);
  const int A=10626,B=735471; int nt=max(1u,thread::hardware_concurrency()); vector<vector<uint32_t>> H4(nt),H8(nt); vector<double> inner(nt,0); vector<vector<uint32_t>> H1(nt);
  vector<double> top; for(int m=1;m<=L;m++)for(int a=0;a<3;a++)top.push_back(at(m,a)[cs]*pow(G,m-L));
  vector<El> by[3][3][4]; for(auto&e:E)by[e.a][e.c-1][e.w3].push_back(e);
  vector<thread> th; for(int id=0;id<nt;id++)th.emplace_back([&,id]{mt19937_64 R(12345+id);auto U=[&]{return (R()>>11)*0x1p-53;};
    auto&h4=H4[id];auto&h8=H8[id];auto&h1=H1[id];h1.assign(144,0);h4.assign(6*A,0);h8.assign(3*B,0); double tw=0;for(double x:top)tw+=x;
    for(long long z=NS*id/nt;z<NS*(id+1)/nt;z++){
      double u=U()*tw; size_t j=0; while(j+1<top.size()&&(u-=top[j])>=0)j++; int m=j/3+1,a=j%3,s=cs,P[24]; for(int i=0;i<24;i++)P[i]=i;
      while(true){double w[12],sum=0; for(int c=1;c<=3;c++)for(int t=0;t<4;t++){int k=(c-1)*4+t; w[k]=(c<=m&&cnt[c-1][t])?cnt[c-1][t]*pow(G,-c)*bef(m-c,a,T[a][(4-t)&3][s]):0; sum+=w[k];}
        u=U()*sum; int k=0,last=-1; for(int q=0;q<12;q++)if(w[q]>0)last=q; while(k<last&&(u-=w[k])>=0)k++; while(w[k]<=0)k++;
        int c=k/4+1,t=k%4; auto&g=by[a][c-1][t]; const El&e=g[R()%g.size()]; inner[id]+=e.w3==0;
        int Q[24];for(int i=0;i<24;i++)Q[i]=P[e.p[i]]; copy(Q,Q+24,P); s=T[a][(4-t)&3][s]; m-=c; if(m==0)break;
        double x=at(m,(a+1)%3)[s],y=at(m,(a+2)%3)[s]; a=(U()*(x+y)<x)?(a+1)%3:(a+2)%3;}
      if(s!=0)die("sampled word does not start at solved");
      uint32_t b[6]={};for(int i=0;i<24;i++){b[face_[i]]|=1u<<P[i];h1[P[i]*6+face_[i]]++;} for(int q=0;q<6;q++)h4[q*A+rank_(b[q])]++; for(int q=0;q<3;q++)h8[q*B+rank_(b[2*q]|b[2*q+1])]++;}});
  for(auto&x:th)x.join(); double in=0;for(double x:inner)in+=x; printf("RESULT mean corner-fixing syllables per word %.4f\n",in/NS);
  auto rep=[&](vector<vector<uint32_t>>&H,int parts,int n,const char*name){for(int i=1;i<nt;i++)for(size_t k=0;k<H[0].size();k++)H[0][k]+=H[i][k];
    double ex=(double)NS/n; for(int q=0;q<parts;q++){auto b=H[0].begin()+(size_t)q*n; auto mn=*min_element(b,b+n),mx=*max_element(b,b+n); double v2=0;for(int k=0;k<n;k++){double d=b[k]/ex-1;v2+=d*d;} v2/=n;
      printf("RESULT %s %d expected %.1f min %u max %u mindensity %.4f noise %.4f excess %.5f\n",name,q,ex,mn,mx,mn/ex,1/sqrt(ex),sqrt(max(0.0,v2-1/ex)));}};
  double l1=9,g1=0;for(int k=0;k<144;k++){double x=0;for(auto&h:H1)x+=h[k];x*=6.0/NS;l1=min(l1,x);g1=max(g1,x);}
  printf("RESULT colour at one location: density over all 144 (location, colour) from %.5f to %.5f, noise %.5f\n",l1,g1,sqrt(5.0/NS));
  rep(H4,6,A,"colour"); rep(H8,3,B,"pair");
  // low-noise test: pool pair classes by their centres-only density, compare with what the samples show
  auto D=pairDensity(L,false); vector<int> o(B);for(int i=0;i<B;i++)o[i]=i; sort(o.begin(),o.end(),[&](int x,int y){return D[x]<D[y];});
  int cut[]={0,10,100,1000,10000,100000,B-10000,B-100,B-1,B}; for(int q=0;q+1<10;q++){double d=0,h=0;int n=cut[q+1]-cut[q];for(int i=cut[q];i<cut[q+1];i++){d+=D[o[i]];h+=H8[0][o[i]];}
    double ex=(double)NS*n/B; printf("RESULT pair classes ranked %d-%d: density centres-only %.4f, given worst corner %.4f +- %.4f\n",cut[q]+1,cut[q+1],d/n,h/ex,sqrt(max(h,1.0))/ex);}
}
'''


def corner_tables():
    """turn tables on the 3,674,160 corner states, built from the SAME sticker permutations as the centres"""
    fixed = {i for i, p in enumerate(CORNERS) if all(lay(p, a) == 0 for a in range(3))}
    cubie = {}
    for i, p in enumerate(CORNERS):
        if i not in fixed:
            cubie.setdefault(tuple(lay(p, a) for a in range(3)), i)
    start = bytes(sorted(cubie.values()))
    quarter = [bytes(COR[a, (0, 0, 1)]) + bytes(range(24, 256)) for a in range(3)]
    index, states, nxt = {start: 0}, [start], [array('i') for _ in range(3)]
    for s in states:
        for a in range(3):
            t = s.translate(quarter[a])
            k = index.get(t)
            if k is None:
                k = index[t] = len(states); states.append(t)
            nxt[a].append(k)
    check(len(states) == NC, 'corner group has 3,674,160 states')
    out = []
    for t in nxt:
        t2 = array('i', [t[x] for x in t]); t3 = array('i', [t[x] for x in t2])
        check(all(t[x] == i for i, x in enumerate(t3)), 'a turn has order 4')
        out += [array('i', range(NC)), t, t2, t3]
    return out


def joint_run(mode, extra):
    with tempfile.TemporaryDirectory() as d:
        src, exe, data = (os.path.join(d, x) for x in ('j.cpp', 'j', 'data'))
        with open(src, 'w') as f:
            f.write(CPP)
        subprocess.run(['c++', '-O3', '-std=c++17', '-pthread', src, '-o', exe], check=True)
        with open(data, 'wb') as f:
            for t in corner_tables():
                t.tofile(f)
            rec = list(CFACE) + [len(CEN)]
            for (a, w), p in CEN.items():
                rec += [a, w[2], COST[w], odd(WNG[a, w]), *p]
            array('i', rec).tofile(f)

        def go(*a):
            out = subprocess.run([exe, data, *map(str, a)], check=True, text=True, stdout=subprocess.PIPE).stdout
            return [l.split()[1:] for l in out.splitlines() if l.startswith('RESULT')]

        if mode == 'sign':
            print('CORNERS x WING SIGN: worst ratio with corners alone, and with the wing sign added')
            for L in (29, 30):
                print('  ' + ' '.join(go(-2, L)[0]), flush=True)
        elif mode == 'pair':
            print('LOCATION SET OF TWO OPPOSITE COLOURS, centres only: 735471 classes')
            for r in go(-3, DEPTH):
                print('  ' + ' '.join(r), flush=True)
        elif mode == 'joint':
            print('CORNERS x COLOUR AT ONE CENTRE LOCATION: 88 million walk states, 22 million classes')
            print('  location        L   average   worst corner   worst joint class   lowest density given corner   classes < 1')
            for i in extra or [0]:
                for r in go(i, DEPTH):
                    print(f'  {str(CENTRES[i]):12s}  {r[3]:>3s}  {float(r[5]):8.4f}   {float(r[7]):10.5f}   {float(r[9]):14.5f}'
                          f'   {float(r[11]):20.5f}   {r[13]:>18s}', flush=True)
        else:
            M = extra[0] if extra else 20
            print(f'SAMPLING {M} million random words of cost <= {DEPTH} that end on the worst corner state')
            for r in go(-1, DEPTH, M):
                print('  ' + ' '.join(r), flush=True)


def verdict():
    print("""
VERDICT (numbers recorded from the sign, pair, joint and sample modes, floating point, L = 30)
  Needed for BTM >= 31: a class with ratio < 1.  Worst corner state: 17.84.  A refinement must supply a density < 0.056.
  added to corners              worst density found                       resulting ratio
  wing sign                     1 (imbalance 3e-16, every corner state)   17.84
  colour at one location        0.9999 (location 0, every corner state)   17.84
  location set of one colour    0.98 (centres alone)                      about 17.5 if independent of corners
  location set of two           0.864 (centres alone); the same classes   about 15.4 if independent of corners
    opposite colours            have 0.89-0.93 given the worst corner
  full colouring                not computed (3e15 classes)               unknown
  None of the tested quotients gets BTM past 30.  Corners work because 15 of 63 elements per axis do nothing to them, so
  they mix slowly.  All 63 act on the centres, so centre classes even out long before 30 moves.""")


if __name__ == '__main__':
    args, t0 = sys.argv[1:], time.time()
    if args and args[0] in ('sign', 'pair', 'joint', 'sample') and all(x.isdigit() for x in args[1:]):
        joint_run(args[0], [int(x) for x in args[1:]])
    elif all(x in ('1', '2', '3', '4') for x in args):
        for x in args or '1234':
            (part1, part2, part3, part4)[int(x) - 1]()
        if not args:
            verdict()
    else:
        raise SystemExit(__doc__)
    print(f'\ndone in {time.time() - t0:.0f} s', file=sys.stderr)
