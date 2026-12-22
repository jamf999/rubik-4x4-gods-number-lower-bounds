#!/usr/bin/env python3
"""Generates GodsNumber/CornerCount.lean: the 3674160 corner states of the 4x4x4 (DBL corner fixed), the
quarter turns acting on them, and the per-corner counting recurrence.  Standard library only, exact integers.

Usage:  cornergen.py                       check the tables and write the Lean file
        cornergen.py --check METRIC L ...  also run the recurrence (BTM, SSTM, OBTM) and print min and total.
                                           BTM 29 and SSTM 32 are compared with the values of
                                           ../lower/corner_exact.py.  Takes minutes and several GB of memory.

Conventions.  They follow the Lean model, where a word grows on the right: g -> g * ft a w, (g*h) i = g (h i).
Cubies 0..6 are the corners other than DBL.  Every cubie has a reference sticker (the one on its axis-0 face)
and a cyclic order of its three stickers (`tw` in Lean).  The state (p, o) of g says that g sends the
reference sticker of cubie j to the sticker o[j] steps after the reference sticker of cubie p[j].
If a quarter turn t is (pos, add) in the same sense, then g * t is
        p'[j] = p[pos[j]],   o'[j] = o[pos[j]] + add[j]  (mod 3).
So the rank of p' depends only on the rank of p, and the twist code of o' only on that of o: a quarter turn
is one table with 5040 entries and one with 729.  (corner_exact.py multiplies on the other side.  A word read
backwards is again a canonical word of the same cost, so the counts for "cost <= L" agree state by state.)

Code of a state: rank(p)*729 + sum(o[i]*3^i, i<6), with the lexicographic rank; o[6] = -(o[0]+..+o[5]) mod 3.
"""
import os
import sys
from itertools import permutations, product

NP, NT = 5040, 729
NC = NP * NT
HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, 'GodsNumber', 'CornerCount.lean')
EXPECTED = {   # (metric, L): (minimum over corners, total), from lower/corner_exact.py
    ('BTM', 29): (835556408429374189280933103305520939928, 11465328645874141502839693579536637209947015872),
    ('SSTM', 32): (1204310561442053386623759137062951387136, 12746050457524172228575470938111456643646540480)}


def check(ok, what):
    if not ok:
        raise SystemExit('CHECK FAILED: ' + what)


# ---------------------------------------------------------------- geometry on the 6x6x6 grid
CORNERS = [v for v in product((5, 0), repeat=3) if v != (0, 0, 0)]


def rot(p, a):
    """quarter turn about axis a of a grid cell: (x_b, x_c) -> (5 - x_c, x_b)"""
    b, c = (a + 1) % 3, (a + 2) % 3
    q = list(p)
    q[b], q[c] = 5 - p[c], p[b]
    return tuple(q)


def stickers(v):
    """the three sticker cells of corner v in cyclic order, starting with the one on the axis-0 face"""
    order = (0, 1, 2) if sum(x == 5 for x in v) % 2 else (0, 2, 1)
    near = [1 if x == 0 else 4 for x in v]
    return [tuple(v[i] if i == k else near[i] for i in range(3)) for k in order]


def quarter_turns():
    """for each axis a: (pos, add) of the quarter turn of layer 3, the four corners with x_a = 5"""
    out = []
    for a in range(3):
        pos, add = list(range(7)), [0] * 7
        for j, v in enumerate(CORNERS):
            if v[a] == 5:
                w = rot(v, a)
                pos[j] = CORNERS.index(w)
                sv, sw = stickers(v), stickers(w)
                add[j] = sw.index(rot(sv[0], a))
                check(all(sw.index(rot(sv[k], a)) == (k + add[j]) % 3 for k in range(3)), 'cyclic order')
        check(sorted(pos) == list(range(7)), 'pos is a permutation')
        check(sum(p != j for j, p in enumerate(pos)) == 4 and sum(add) % 3 == 0, '4 corners move, twist sum 0')
        out.append((pos, add))
    return out


def sticker_tables():
    """in the sticker numbering of gen_lean.py (sorted cells): reference stickers; cubie and twist by sticker"""
    cells = sorted(s for v in [(0, 0, 0)] + CORNERS for s in stickers(v))
    ref = [cells.index(stickers(v)[0]) for v in CORNERS]
    cubie, twist = [7] * 24, [0] * 24            # cubie 7 is DBL
    for j, v in enumerate(CORNERS):
        for k, s in enumerate(stickers(v)):
            cubie[cells.index(s)], twist[cells.index(s)] = j, k
    return ref, cubie, twist


# ---------------------------------------------------------------- the action on codes
PERMS = list(permutations(range(7)))
RANK = {p: k for k, p in enumerate(PERMS)}


def turn_parts(pos, add):
    """tables of p -> p' on ranks and of o -> o' on twist codes"""
    P = [RANK[tuple(p[x] for x in pos)] for p in PERMS]
    Q = []
    for code in range(NT):
        o = [code // 3**i % 3 for i in range(6)]
        o.append(-sum(o) % 3)
        Q.append(sum((o[pos[j]] + add[j]) % 3 * 3**j for j in range(6)))
    for T in (P, Q):
        check(sorted(T) == list(range(len(T))), 'turn is a bijection')
        check(all(T[T[T[T[x]]]] == x for x in range(len(T))), 'turn has order 4')
    return P, Q


def full_table(P, Q):
    """s -> state after the quarter turn, for all NC states"""
    return [729 * x + y for x in P for y in Q]


# ---------------------------------------------------------------- counting (same recurrence as the Lean code)
def corner_num(metric):
    """N[q][c] = number of w in Z4^3, w != 0, of cost c whose last coordinate is q"""
    ok = {'BTM': lambda i, j: True, 'SSTM': lambda i, j: i == j, 'OBTM': lambda i, j: i == 0 or j == 3}[metric]
    red = lambda v: tuple((x - v[0]) % 4 for x in v[1:])
    moves = {red([t if i <= l <= j else 0 for l in range(4)])
             for i in range(4) for j in range(i, 4) if ok(i, j) for t in (1, 2, 3)} - {(0, 0, 0)}
    cost = {(0, 0, 0): 0}
    front = [(0, 0, 0)]
    while front:
        new = []
        for v in front:
            for m in moves:
                w = tuple((x + y) % 4 for x, y in zip(v, m))
                if w not in cost:
                    cost[w] = cost[v] + 1
                    new.append(w)
        front = new
    check(len(cost) == 64 and max(cost.values()) == 3, 'axis group: 64 elements, cost at most 3')
    N = [[0] * 4 for _ in range(4)]
    for w, c in cost.items():
        if c:
            N[w[2]][c] += 1
    return N


def ball(metric, L, turns):
    """list over corner states of the number of canonical words of cost <= L with that state"""
    N = corner_num(metric)
    inv = []                                     # inv[a][q][s] = s after 4-q quarter turns about a
    for t in turns:
        t2 = [t[x] for x in t]
        inv.append((None, [t[x] for x in t2], t2, t))
    delta = [0] * NC
    delta[0] = 1
    before = {0: [delta] * 3}                    # before[n][a]: words of cost n, last axis not a (or empty)
    cum = delta
    for n in range(1, L + 1):
        W = []
        for a in range(3):
            tot = [0] * NC
            for q in range(4):
                part = None
                for c in range(1, min(3, n) + 1):
                    k = N[q][c]
                    if k:
                        src = before[n - c][a]
                        part = [k * x for x in src] if part is None else [y + k * x for x, y in zip(src, part)]
                if part is not None:
                    tot = [x + y for x, y in zip(tot, part if q == 0 else map(part.__getitem__, inv[a][q]))]
            W.append(tot)
        before.pop(n - 3, None)
        before[n] = [[x + y for x, y in zip(W[(a + 1) % 3], W[(a + 2) % 3])] for a in range(3)]
        cum = [c + x + y for c, x, y in zip(cum, W[0], before[n][0])]
        print(f'  {metric} cost {n} done', file=sys.stderr, flush=True)
    return cum


# ---------------------------------------------------------------- Lean output
pack = lambda xs, b: sum(x << (b * i) for i, x in enumerate(xs))

TEMPLATE = r'''import GodsNumber.Corner

/-! Generated by cornergen.py.

# Corner states and the per-corner counting recurrence

With the DBL corner fixed there are `NC = 7! * 3^6` corner states. Cubies `0..6` are the other corners,
in the order @ORDER@ (grid cells).
Each has a reference sticker, the one on its axis-0 face. The state `(p, o)` of `g` says:
`g` sends the reference sticker of cubie `j` to the sticker `o j` steps (of `tw`) after the
reference sticker of cubie `p j`. Its code is `rank p * 729 + ∑ i < 6, o i * 3 ^ i`.

`cornerQuarterTurn a` is `g ↦ g * ft a (0, 0, 1)` on codes, the side on which `Can.step` extends words.

The definitions run fast when compiled. They are *not* suited to `decide +kernel` at size `NC`:
the kernel sees an `Array` as a `List`, so every access is linear in the index. -/
namespace Cube4

/-- number of corner states -/
def NC : Nat := 3674160

/-! ## Codes -/
/-- lexicographic (Lehmer) rank of a list of distinct numbers among its rearrangements -/
def lehmerRank : List Nat → Nat
  | [] => 0
  | x :: xs => xs.countP (· < x) * xs.length.factorial + lehmerRank xs

/-- the rearrangement of the increasing list `avail` (of length `n`) with rank `k` -/
def lehmerUnrank : (n : Nat) → (avail : List Nat) → (k : Nat) → List Nat
  | 0, _, _ => []
  | n + 1, avail, k =>
    let x := avail.getD (k / n.factorial) 0
    x :: lehmerUnrank n (avail.erase x) (k % n.factorial)

/-- `∑ i < 6, o i * 3 ^ i`; the seventh twist is determined by the others -/
def twistCode (o : List Nat) : Nat := (o.take 6).foldr (fun t c => t + 3 * c) 0

/-- all seven twists -/
def twistDecode (c : Nat) : List Nat :=
  let o := (List.range 6).map fun i => c / 3 ^ i % 3
  o ++ [(3 - o.sum % 3) % 3]

def encodeCorner (p o : List Nat) : Nat := lehmerRank p * 729 + twistCode o
def decodeCorner (s : Nat) : List Nat × List Nat :=
  (lehmerUnrank 7 (List.range 7) (s / 729), twistDecode (s % 729))

/-- reference sticker of cubie `j` (class 0) -/
def cornerRef (j : Nat) : Nat := (@REF@ >>> (5 * j)) % 32
/-- cubie of corner sticker `i`; 7 is DBL -/
def cornerCubie (i : Nat) : Nat := (@CUBIE@ >>> (3 * i)) % 8
/-- steps of `tw` from the reference sticker of its cubie to corner sticker `i` -/
def cornerTwist (i : Nat) : Nat := (@TWIST@ >>> (2 * i)) % 4

/-- code of the corner state of a map on corner stickers; use it as `cornerCode (g 0)` -/
def cornerCode (f : Fin 24 → Fin 24) : Nat :=
  let im := (List.range 7).map fun j => (f (Fin.ofNat 24 (cornerRef j))).val
  encodeCorner (im.map cornerCubie) (im.map cornerTwist)

/-! ## Quarter turns -/
/-- where the quarter turn of layer 3 about axis `a` sends the cubies -/
def turnPos (a : Fin 3) : List Nat := match a with | 0 => @POS0@ | 1 => @POS1@ | 2 => @POS2@
/-- the twists it adds -/
def turnAdd (a : Fin 3) : List Nat := match a with | 0 => @ADD0@ | 1 => @ADD1@ | 2 => @ADD2@

/-- the turn on permutations: `p' j = p (pos j)` -/
def permTurn (a : Fin 3) (p : List Nat) : List Nat := (turnPos a).map fun x => p.getD x 0
/-- the turn on twists: `o' j = o (pos j) + add j` -/
def twistTurn (a : Fin 3) (o : List Nat) : List Nat :=
  List.zipWith (fun x t => (o.getD x 0 + t) % 3) (turnPos a) (turnAdd a)

/-- `permTurn` on ranks, 13 bits per entry -/
def permTab (a : Fin 3) : Nat := match a with
  | 0 => @P0@
  | 1 => @P1@
  | 2 => @P2@
/-- `twistTurn` on twist codes, 10 bits per entry -/
def twistTab (a : Fin 3) : Nat := match a with
  | 0 => @Q0@
  | 1 => @Q1@
  | 2 => @Q2@

/- The tables do what `permTurn` and `twistTurn` say. These are evaluated tests, not theorems: `decide +kernel`
on all 3 * 5040 ranks at once needs many GB, so a proof has to be split into pieces. -/
#guard (List.finRange 3).all fun a => (List.range 5040).all fun k =>
  (permTab a >>> (13 * k)) % 8192 == lehmerRank (permTurn a (lehmerUnrank 7 (List.range 7) k))
#guard (List.finRange 3).all fun a => (List.range 729).all fun c =>
  (twistTab a >>> (10 * c)) % 1024 == twistCode (twistTurn a (twistDecode c))
#guard (List.range 5040).all fun k => lehmerRank (lehmerUnrank 7 (List.range 7) k) == k
#guard (List.range 729).all fun c => twistCode (twistDecode c) == c

/-- code of the state after a quarter turn of layer 3 about axis `a` -/
def quarterCode (a : Fin 3) (s : Nat) : Nat :=
  (permTab a >>> (13 * (s / 729))) % 8192 * 729 + (twistTab a >>> (10 * (s % 729))) % 1024

/-- `quarterCode` on `Fin NC`; the `% NC` never changes the value -/
def cornerQuarterTurn (a : Fin 3) (s : Fin NC) : Fin NC :=
  ⟨quarterCode a s.val % NC, Nat.mod_lt _ (by decide)⟩

/-- `q` quarter turns -/
def cornerTurn (a : Fin 3) (q : Fin 4) (s : Fin NC) : Fin NC := (cornerQuarterTurn a)^[q.val] s

/-! ## The recurrence -/
/-- one array for each axis -/
structure AxisArrays where
  x : Array Nat
  y : Array Nat
  z : Array Nat

def AxisArrays.get (t : AxisArrays) (a : Fin 3) : Array Nat :=
  match a with | 0 => t.x | 1 => t.y | 2 => t.z

/-- all quarter turns as arrays: entry `s` for axis `a` is `cornerQuarterTurn a s`. The packed tables are
unpacked first, because each shift of a packed table costs time linear in its size. -/
def turnArrays : AxisArrays :=
  let mk := fun a : Fin 3 =>
    let p := Array.ofFn fun k : Fin 5040 => (permTab a >>> (13 * k.val)) % 8192 * 729
    let q := Array.ofFn fun c : Fin 729 => (twistTab a >>> (10 * c.val)) % 1024
    Array.ofFn fun s : Fin NC => p.getD (s.val / 729) 0 + q.getD (s.val % 729) 0
  ⟨mk 0, mk 1, mk 2⟩

/-- `cornerNum M q c` at index `4 * q + c`, for `c ≤ 3` -/
def cornerNumArr (M : Metric) : Array Nat :=
  Array.ofFn fun i : Fin 16 => cornerNum M (Fin.ofNat 4 (i.val / 4)) (i.val % 4)

/-- State of the recurrence after cost `n`. `b1`, `b2`, `b3` belong to costs `n`, `n-1`, `n-2`; entry `σ`
for axis `a` counts the words of that cost with corner state `σ` that are empty or end on an axis
other than `a`. An empty array stands for zeros. `ball` counts all words of cost at most `n`. -/
structure CornerLayers where
  b1 : AxisArrays
  b2 : AxisArrays
  b3 : AxisArrays
  ball : Array Nat

/-- cost 0: only the empty word, at state 0 -/
def CornerLayers.init : CornerLayers :=
  let e := Array.ofFn fun s : Fin NC => if s.val = 0 then 1 else 0
  ⟨⟨e, e, e⟩, ⟨#[], #[], #[]⟩, ⟨#[], #[], #[]⟩, e⟩

/-- Words with corner state `s` whose last syllable is on a given axis. `N` is `cornerNumArr`, `T` the
quarter turn of that axis, `b1 b2 b3` the counts for prefixes of cost 1, 2, 3 less. A last syllable with
corner action `q` comes from the state `4 - q` quarter turns after `s`. -/
def cornerEntry (N T b1 b2 b3 : Array Nat) (s : Nat) : Nat :=
  let t1 := T.getD s 0
  let t2 := T.getD t1 0
  let t3 := T.getD t2 0
  let f := fun q t => N.getD (4 * q + 1) 0 * b1.getD t 0 + N.getD (4 * q + 2) 0 * b2.getD t 0 +
    N.getD (4 * q + 3) 0 * b3.getD t 0
  f 0 s + f 1 t3 + f 2 t2 + f 3 t1

/-- words of the next cost ending on axis `a`, by corner state -/
def CornerLayers.words (N : Array Nat) (T : AxisArrays) (L : CornerLayers) (a : Fin 3) : Array Nat :=
  let t := T.get a
  let b1 := L.b1.get a
  let b2 := L.b2.get a
  let b3 := L.b3.get a
  Array.ofFn fun s : Fin NC => cornerEntry N t b1 b2 b3 s.val

def CornerLayers.next (N : Array Nat) (T : AxisArrays) (L : CornerLayers) : CornerLayers :=
  let x := L.words N T 0
  let y := L.words N T 1
  let z := L.words N T 2
  let add := fun u v : Array Nat => Array.ofFn fun s : Fin NC => u.getD s.val 0 + v.getD s.val 0
  let yz := add y z
  let ball := Array.ofFn fun s : Fin NC => L.ball.getD s.val 0 + x.getD s.val 0 + yz.getD s.val 0
  ⟨⟨yz, add x z, add x y⟩, L.b1, L.b2, ball⟩

/-- the layers after cost `n` -/
def cornerLayers (N : Array Nat) (T : AxisArrays) : Nat → CornerLayers
  | 0 => CornerLayers.init
  | n + 1 => (cornerLayers N T n).next N T

/-- entry `σ`: number of canonical words of cost `n` with last axis `a` and corner state `σ` -/
def cntCornerArr (M : Metric) (n : Nat) (a : Fin 3) : Array Nat :=
  match n with
  | 0 => Array.replicate NC 0
  | n + 1 =>
    let N := cornerNumArr M
    let T := turnArrays
    (cornerLayers N T n).words N T a

/-- entry `σ`: number of canonical words of cost at most `d` with corner state `σ`, the empty one included -/
def cornerBallArr (M : Metric) (d : Nat) : Array Nat :=
  (cornerLayers (cornerNumArr M) turnArrays d).ball

/-- smallest entry of an array (0 if it is empty) -/
def arrMin (b : Array Nat) : Nat := b.foldl min (b.getD 0 0)

/-- fewest canonical words of cost at most `d` over all corner states -/
def perCornerBallMin (M : Metric) (d : Nat) : Nat := arrMin (cornerBallArr M d)

/-- number of canonical words of cost at most `d`; to be compared with `ballBound` -/
def cornerBallTotal (M : Metric) (d : Nat) : Nat := (cornerBallArr M d).foldl (· + ·) 0

end Cube4
'''


def lean_file(gens, parts):
    ref, cubie, twist = sticker_tables()
    sub = {'ORDER': ' '.join(''.join(map(str, v)) for v in CORNERS),
           'REF': pack(ref, 5), 'CUBIE': pack(cubie, 3), 'TWIST': pack(twist, 2)}
    for a in range(3):
        sub[f'POS{a}'], sub[f'ADD{a}'] = gens[a]
        sub[f'P{a}'], sub[f'Q{a}'] = hex(pack(parts[a][0], 13)), hex(pack(parts[a][1], 10))
    text = TEMPLATE
    for k, v in sub.items():
        check(text.count(f'@{k}@') == 1, 'template key ' + k)
        text = text.replace(f'@{k}@', str(v))
    return text


def main(argv):
    jobs = []
    if argv:
        rest = argv[1:]
        if argv[0] != '--check' or not rest or len(rest) % 2 or \
                any(m not in ('BTM', 'SSTM', 'OBTM') for m in rest[::2]) or any(not x.isdigit() for x in rest[1::2]):
            raise SystemExit(__doc__)
        jobs = [(m, int(l)) for m, l in zip(rest[::2], rest[1::2])]
    gens = quarter_turns()
    parts = [turn_parts(*g) for g in gens]
    with open(OUT, 'w', encoding='utf-8') as f:
        f.write(lean_file(gens, parts))
    print('wrote', OUT)
    for a, (pos, add) in enumerate(gens):
        print(f'axis {a}: positions {pos}, twists {add}')
    for m in ('BTM', 'SSTM', 'OBTM'):
        print(f'{m:4s} axis elements by corner action (rows) and cost 1..3:', [r[1:] for r in corner_num(m)])
    if jobs:
        turns = [full_table(*p) for p in parts]
    for m, L in jobs:
        cum = ball(m, L, turns)
        got = min(cum), sum(cum)
        del cum
        print(f'{m} L={L}: minimum over corners = {got[0]}, total = {got[1]}', flush=True)
        if (m, L) in EXPECTED:
            check(got == EXPECTED[m, L], f'{m} {L} differs from corner_exact.py')
            print('  agrees with corner_exact.py')


if __name__ == '__main__':
    main(sys.argv[1:])
