#!/usr/bin/env python3
"""Generates GodsNumber/SmallQuotientCount.lean: a quotient of the 3674160 corner states of the 4x4x4 (DBL corner
fixed) with 22680 states, the quarter turns acting on it, the counting recurrence on it, and words for the 162
corner states in its least-hit class.  Standard library only, exact integers.

Usage:  small_quotient_gen.py      run all counts and checks, write the Lean file and
                                   ../results/small_quotient_results.txt.  Under a minute, under 1 GB.

The quotient is the one of ../lower/optimal_quotient.md, section 7: two corner pieces with twist, three by position.
The script there multiplies on the left and follows where five *cubies* go.  In the Lean model a word grows on the
right, g -> g * ft a w, and the quotient which that respects follows what sits at five *places*.  Inverting a word
exchanges the two and keeps its cost, so the counts agree state by state.  `notes_ball` repeats the count in the
form of the notes and `main` compares all states.

Conventions.  Cubies and places are numbered 0..6 and twists are measured as in cornergen.py.  (The notes number
the corners 0..7 with 0 = DBL; their 1 2 3 5 7 are 6 5 4 2 0 here.)  The state of g is
        x = 9*k + t0 + 3*t1
where (c0, .., c4) are the cubies that g puts at places 6 5 4 2 0, k < 2520 is the lexicographic rank of that list
when the cubies are ordered 6 5 4 2 0 3 1, and t0, t1 are the twists of c0, c1.  The identity is state 0.
If a quarter turn t is (pos, add) as in cornergen.py, then g * t puts at a place the cubie c' with pos[c'] = c, where
c is the cubie that g puts there, and the twist grows by add[c'].
"""
import os
import re
import sys
from array import array
from collections import Counter
from itertools import permutations, product

sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path[:0] = [HERE, os.path.join(HERE, '..', 'lower')]
from cornergen import (CORNERS, NC, NT, PERMS, RANK, check, corner_num, full_table, pack, quarter_turns,  # noqa: E402
                       sticker_tables, stickers, turn_parts)
from count_bounds import N4, axis_poly, moves, spheres  # noqa: E402
from gen4 import axis_element, corn  # noqa: E402

DATA = os.path.join(HERE, 'GodsNumber', 'Data.lean')
OUT = os.path.join(HERE, 'GodsNumber', 'SmallQuotientCount.lean')
LOG = os.path.normpath(os.path.join(HERE, '..', 'results', 'small_quotient_results.txt'))
JOBS = (('BTM', 29), ('SSTM', 32))
EXPECTED = {('BTM', 29): 320137599932532760803935844459789454578423}     # optimal_quotient.md, section 7

NSQ = 22680
CLASS = NC // NSQ                                # corner states per quotient state
CAPACITY = N4 // NSQ                             # positions per quotient state
BLOCK = 540                                      # table entries per number in the Lean file (one number per c0, c1)
TWIST, PLACE = (1, 2), (3, 5, 7)                 # tracked corner pieces in the numbering of the notes
CELLS = sorted([(0, 0, 0)] + CORNERS)            # that numbering
ORDER = [CORNERS.index(CELLS[c]) for c in TWIST + PLACE + tuple({1, 2, 3, 4, 5, 6, 7} - {*TWIST, *PLACE})]
PLACED = list(permutations(ORDER, 5))            # (c0, .., c4) by rank; the first one is the identity
RANK5 = {c: k for k, c in enumerate(PLACED)}
LINES = []


def say(line=''):
    print(line, flush=True)
    LINES.append(line)


# ---------------------------------------------------------------- the quotient
def turn_table(pos, add):
    """x -> state after the quarter turn (pos, add), for all NSQ states"""
    back = [pos.index(c) for c in range(7)]
    out = []
    for c in PLACED:
        d = tuple(back[j] for j in c)
        out += [9 * RANK5[d] + (t0 + add[d[0]]) % 3 + 3 * ((t1 + add[d[1]]) % 3) for t1 in range(3) for t0 in range(3)]
    check(sorted(out) == list(range(NSQ)), 'turn is a bijection')
    check(all(out[out[out[out[x]]]] == x for x in range(NSQ)), 'turn has order 4')
    return out


def reached(turns):
    """number of states reached from the identity by quarter turns"""
    seen, front = {0}, [0]
    while front:
        front = list({t[x] for x in front for t in turns} - seen)
        seen.update(front)
    return len(seen)


def projection():
    """corner state (code of cornergen.py) -> quotient state, for all NC corner states"""
    twists = []
    for code in range(NT):
        o = [code // 3**i % 3 for i in range(6)]
        twists.append(o + [-sum(o) % 3])
    out = array('H')
    for p in PERMS:
        c = tuple(p.index(q) for q in ORDER[:5])
        k, i, j = 9 * RANK5[c], c[0], c[1]
        out.extend([k + o[i] + 3 * o[j] for o in twists])
    return out


# ---------------------------------------------------------------- counting
def multiplicities(metric):
    """N[q][c] = number of w in Z4^4 / diagonal, w != 0, of cost c that turn layer 3 by q when layer 0 is held still"""
    norm = lambda v: tuple((x - v[0]) % 4 for x in v)
    gens = {norm(v) for v in moves(4, metric)}
    cost = {(0,) * 4: 0}
    front = list(cost)
    while front:
        new = []
        for v in front:
            for m in gens:
                w = norm(tuple(x + y for x, y in zip(v, m)))
                if w not in cost:
                    cost[w] = cost[v] + 1
                    new.append(w)
        front = new
    N = [[0] * 4 for _ in range(4)]
    for w, c in cost.items():
        if c:
            N[w[3]][c] += 1
    check(N == corner_num(metric), 'multiplicities agree with cornergen.py')
    check([sum(r[c] for r in N) for c in range(4)] == axis_poly(4, metric), 'multiplicities add up to axis_poly')
    return N


def ball(N, L, turns):
    """list over quotient states of the number of canonical words of cost <= L (the recurrence of cornergen.ball)"""
    back = []                                    # back[a][q][x] = x after 4-q quarter turns about a
    for t in turns:
        t2 = [t[x] for x in t]
        back.append((range(NSQ), [t[x] for x in t2], t2, t))
    delta = [1] + [0] * (NSQ - 1)
    before = {0: [delta] * 3}                    # before[n][a]: words of cost n, last axis not a (or empty)
    cum = delta
    for n in range(1, L + 1):
        W = []
        for a in range(3):
            tot = [0] * NSQ
            for q in range(4):
                for c in range(1, min(3, n) + 1):
                    if N[q][c]:
                        k, src = N[q][c], before[n - c][a]
                        tot = [x + k * src[y] for x, y in zip(tot, back[a][q])]
            W.append(tot)
        before.pop(n - 3, None)
        before[n] = [[x + y for x, y in zip(W[(a + 1) % 3], W[(a + 2) % 3])] for a in range(3)]
        cum = [c + x + y for c, x, y in zip(cum, W[0], before[n][0])]
    return cum


def notes_ball(N, L):
    """The count as in optimal_quotient.md, section 7: words grow on the left, tables from gen4.py, and a state says
    which stickers the cubies TWIST and which places (+100) the cubies PLACE have reached.  {state: count}"""
    g = [axis_element(a, (0, 0, 0, 1))[0] for a in range(3)]
    cells = sorted({s[0] for s in corn})
    cub = [cells.index(s[0]) for s in corn]
    step = lambda a, x: g[a][x] if x < 100 else 100 + cub[g[a][cub.index(x - 100)]]
    states = [tuple(cub.index(c) for c in TWIST) + tuple(100 + c for c in PLACE)]
    index, turns = {states[0]: 0}, ([], [], [])
    for s in states:                             # grows while it runs
        for a in range(3):
            y = tuple(step(a, x) for x in s)
            if y not in index:
                index[y] = len(states)
                states.append(y)
            turns[a].append(index[y])
    check(len(states) == NSQ, 'the notes have the same number of states')
    total = {0: [1] + [0] * (NSQ - 1)}           # total[m]: words of cost m;  ending[m][a]: those ending on axis a
    ending = {0: [[0] * NSQ] * 3}
    cum = total[0]
    for m in range(1, L + 1):
        ending[m] = []
        for a, t in enumerate(turns):
            new, to = [0] * NSQ, range(NSQ)
            for q in range(4):
                for c in range(1, min(3, m) + 1):
                    k = N[q][c]
                    for y, u, e in zip(to, total[m - c], ending[m - c][a]):
                        new[y] += k * (u - e)
                to = [t[y] for y in to]
            ending[m].append(new)
        total[m] = [sum(x) for x in zip(*ending[m])]
        cum = [x + y for x, y in zip(cum, total[m])]
    return dict(zip(states, cum))


def notes_state(x):
    """state of the notes that belongs to quotient state x: that of the inverse"""
    c, t = PLACED[x // 9], (x % 3, x // 3 % 3)
    sticker = {tuple((5 if p > 0 else 0) if n else (4 if p > 0 else 1) for p, n in zip(*s)): i for i, s in enumerate(corn)}
    return tuple(sticker[stickers(CORNERS[c[i]])[-t[i] % 3]] for i in range(2)) + \
        tuple(100 + CELLS.index(CORNERS[j]) for j in c[2:])


# ---------------------------------------------------------------- words
def shortest_words(tables, goals):
    """[word for each corner state in goals] and the largest distance, by breadth-first search over all NC states.
    The letter 64*a + 16*q is ft a (0, 0, q), and the word [l1, .., ln] is the product l1 * .. * ln."""
    last = bytearray(NC)                         # 3*a + q for the last letter; 0 = not reached
    last[0] = 255
    front, depth = [0], 0
    while front:
        new = []
        for s in front:
            for a, T in enumerate(tables):
                y = s
                for q in (1, 2, 3):
                    y = T[y]
                    if not last[y]:
                        last[y] = 3 * a + q
                        new.append(y)
        front = new
        depth += bool(new)
    check(0 not in last, 'every corner state is reached')
    words = []
    for s in goals:
        w = []
        while s:
            a, q = (last[s] - 1) // 3, (last[s] - 1) % 3 + 1
            w.append(64 * a + 16 * q)
            for _ in range(4 - q):
                s = tables[a][s]
        words.append(w[::-1])
    return words, depth


def corner_state_of_word():
    """ws -> corner state code, through a copy of `evalN` (Lower.lean) that reads the packed tables of Data.lean"""
    with open(DATA, encoding='utf-8') as f:
        text = f.read()
    num = lambda name: int(re.search(rf'def {name} : Nat := (\d+)', text).group(1))
    rot, lay = ([num(name + str(a)) for a in range(3)] for name in ('rotT', 'layT'))
    ref, cubie, twist = sticker_tables()

    def eval_word(ws, i):
        for n in reversed(ws):
            a = n // 64
            for _ in range(((n % 64 * 4) >> (2 * (lay[a] >> 2 * i & 3))) % 4):
                i = rot[a] >> 5 * i & 31
        return i

    def state(ws):
        im = [eval_word(ws, i) for i in ref]
        return RANK[tuple(cubie[i] for i in im)] * NT + sum(twist[i] * 3**j for j, i in enumerate(im[:6]))
    return state


# ---------------------------------------------------------------- Lean output
TEMPLATE = r'''import GodsNumber.Main
import GodsNumber.Corner
import GodsNumber.CornerCount

/-! Generated by small_quotient_gen.py.

# A quotient of the corner states with 22680 states

Of the corner state of `g` (`GodsNumber.CornerCount`) this keeps which cubies `g` puts at the places `6 5 4 2 0`, and
the twists of the first two. The `162` corner states of a class differ in the cubies at places `3 1` and in the
other twists.

Let `c0 .. c4` be the cubies at places `6 5 4 2 0` and `t0`, `t1` the twists of `c0`, `c1`. The code of the state is
`9 * k + t0 + 3 * t1`, where `k < 2520` is the lexicographic rank of `c0 .. c4` when the cubies are ordered
`6 5 4 2 0 3 1` (`sqOrder`). The identity has code 0.

Turns act on the right, `g ↦ g * ft a (0, 0, 1)`, as in `GodsNumber.CornerCount`. Therefore the quotient has to follow
what sits at fixed places. `lower/optimal_quotient.md` multiplies on the left and follows where fixed cubies go;
inverting the words turns one into the other, so the counts are the same.

Values computed by small_quotient_gen.py in exact integers. Each state holds
`162 * (24!)^2 / 24^6 = @CAPACITY@` positions.

| metric | cost at most | fewest words in a state | state | words / positions |
|---|---|---|---|---|
| BTM | 29 | @BTMMIN@ | @BTMARG@ | @BTMRATIO@ |
| SSTM | 32 | @SSTMMIN@ | @SSTMARG@ | @SSTMRATIO@ |

**Only the BTM ratio is below 1.** This quotient can prove BTM ≥ 30. It says nothing about SSTM ≥ 33.

The recurrence is the one of `GodsNumber.CornerCount` and runs fast when compiled. Do **not** evaluate it with
`decide +kernel`, even at this size: the kernel sees an `Array` as a `List`, so every access is linear in the index and
the time grows with the square of the number of states. Measured on up to 64 states and extrapolated, depth 1 alone
would take about 15 hours. -/
namespace Cube4

/-- number of quotient states: `7 * 6 * 5 * 4 * 3` placements times `3 * 3` twists -/
def NSQ : Nat := 22680

/-! ## States -/
/-- places and cubies, the tracked places first: `6 5` with twist, `4 2 0` without; `3 1` are not tracked -/
def sqOrder : List Nat := @ORDER@

/-- the cubies at places `6 5 4 2 0` in state `x` -/
def sqCubies (x : Nat) : List Nat := (lehmerUnrank 7 sqOrder (2 * (x / 9))).take 5
/-- the twists of the first two of them -/
def sqTwists (x : Nat) : List Nat := [x % 3, x / 3 % 3]

/-- quotient state of the corner state with code `s` (`encodeCorner`) -/
def sqOfCorner (s : Nat) : Nat :=
  let (p, o) := decodeCorner s
  let c := sqOrder.map fun q => p.idxOf q
  let t := fun i => o.getD (c.getD i 0) 0
  lehmerRank (c.map fun j => sqOrder.idxOf j) / 2 * 9 + t 0 + 3 * t 1

/-- the state of the identity -/
def sqId : Nat := 0

/-! ## Quarter turns -/
/-- the quarter turn of layer 3 about axis `a` on cubies and twists: a place gets the cubie that `turnPos a` sends to
the one that was there -/
def sqTurnParts (a : Fin 3) (c t : List Nat) : List Nat × List Nat :=
  let c' := c.map fun j => (turnPos a).idxOf j
  (c', List.zipWith (fun x j => (x + (turnAdd a).getD j 0) % 3) t c')

/-- `sqTurnParts` on codes, 15 bits per entry. There is one number for each of the 42 choices of `c0`, `c1`, with 540
entries. A single number for the whole table takes seconds to elaborate, and every access copies it. -/
def sqTab (a : Fin 3) : List Nat := match a with
  | 0 => @T0@
  | 1 => @T1@
  | 2 => @T2@

/-- code of the state after a quarter turn of layer 3 about axis `a` -/
def sqQuarterCode (a : Fin 3) (x : Nat) : Nat :=
  ((sqTab a).getD (x / @BLOCK@) 0 >>> (15 * (x % @BLOCK2@))) % 32768

/-- `sqQuarterCode` on `Fin NSQ`; the `% NSQ` never changes the value -/
def sqQuarterTurn (a : Fin 3) (x : Fin NSQ) : Fin NSQ :=
  ⟨sqQuarterCode a x.val % NSQ, Nat.mod_lt _ (by decide)⟩

/- Evaluated tests, not theorems. The table does what `sqTurnParts` says, and passing to the quotient commutes with
quarter turns (tried on one twist code for each of the 5040 placements; the generator tries all corner states). -/
#guard (List.finRange 3).all fun a => (List.range NSQ).all fun x =>
  let y := sqQuarterCode a x
  y < NSQ && (sqCubies y, sqTwists y) == sqTurnParts a (sqCubies x) (sqTwists x)
#guard (List.finRange 3).all fun a => (List.range 5040).all fun k =>
  let s := 729 * k + 37 * k % 729
  sqOfCorner (quarterCode a s) == sqQuarterCode a (sqOfCorner s)
#guard sqOfCorner 0 == sqId

/-- all quarter turns as arrays: entry `x` for axis `a` is `sqQuarterTurn a x` -/
def sqTurnArrays : AxisArrays :=
  let mk := fun a : Fin 3 => Array.ofFn fun x : Fin NSQ => (sqQuarterTurn a x).val
  ⟨mk 0, mk 1, mk 2⟩

/-! ## The recurrence

`CornerLayers.init`, `CornerLayers.words`, `CornerLayers.next` and `cornerLayers` with `NSQ` in place of `NC`. -/
/-- cost 0: only the empty word, at the identity -/
def CornerLayers.sqInit : CornerLayers :=
  let e := Array.ofFn fun x : Fin NSQ => if x.val = sqId then 1 else 0
  ⟨⟨e, e, e⟩, ⟨#[], #[], #[]⟩, ⟨#[], #[], #[]⟩, e⟩

/-- words of the next cost ending on axis `a`, by quotient state -/
def CornerLayers.sqWords (N : Array Nat) (T : AxisArrays) (L : CornerLayers) (a : Fin 3) : Array Nat :=
  let t := T.get a
  let b1 := L.b1.get a
  let b2 := L.b2.get a
  let b3 := L.b3.get a
  Array.ofFn fun x : Fin NSQ => cornerEntry N t b1 b2 b3 x.val

def CornerLayers.sqNext (N : Array Nat) (T : AxisArrays) (L : CornerLayers) : CornerLayers :=
  let x := L.sqWords N T 0
  let y := L.sqWords N T 1
  let z := L.sqWords N T 2
  let add := fun u v : Array Nat => Array.ofFn fun s : Fin NSQ => u.getD s.val 0 + v.getD s.val 0
  let yz := add y z
  let ball := Array.ofFn fun s : Fin NSQ => L.ball.getD s.val 0 + x.getD s.val 0 + yz.getD s.val 0
  ⟨⟨yz, add x z, add x y⟩, L.b1, L.b2, ball⟩

/-- the layers after cost `n` -/
def sqLayers (N : Array Nat) (T : AxisArrays) : Nat → CornerLayers
  | 0 => CornerLayers.sqInit
  | n + 1 => (sqLayers N T n).sqNext N T

/-- entry `x`: number of canonical words of cost at most `d` in quotient state `x`, the empty one included -/
def sqBallArr (M : Metric) (d : Nat) : Array Nat := (sqLayers (cornerNumArr M) sqTurnArrays d).ball

/-- number of canonical words of cost at most `d` in quotient state `x`; to be compared with the number of positions,
`24 ^ 6 * sqBall M d x < 162 * (24).factorial ^ 2` -/
def sqBall (M : Metric) (d x : Nat) : Nat := (sqBallArr M d).getD x 0

/-! ## The state with the fewest words -/
/-- the state with the fewest words of cost at most 29 in BTM -/
def sqHard : Nat := @HARD@

#guard sqBall btm 29 sqHard == @BTMMIN2@

/-- Shortest words, in the letters of `GodsNumber.Lower`, for the 162 corner states in `sqHard`. The letter
`64 * a + 16 * q` is `ft a (0, 0, q)`. -/
def sqHardWords : List (List Nat) :=
  [@WORDS@]

/- Evaluated test, not a theorem: 162 different corner states, all in the class `sqHard`. -/
#guard
  let codes := sqHardWords.map fun ws => cornerCode fun i => Fin.ofNat 24 (evalN ws 0 i.val)
  sqHardWords.all (fun ws => ws.all (· < 192)) && codes.length == 162 && decide codes.Nodup &&
    codes.all (sqOfCorner · == sqHard)

end Cube4
'''


def lean_file(turns, found, hard, words):
    sub = {'CAPACITY': CAPACITY, 'ORDER': ORDER, 'HARD': hard, 'WORDS': ',\n  '.join(map(str, words)),
           'BTMMIN2': found['BTM'][0], 'BLOCK': BLOCK, 'BLOCK2': BLOCK}
    for m, (low, arg) in found.items():
        sub[m + 'MIN'], sub[m + 'ARG'], sub[m + 'RATIO'] = low, arg, f'{low / CAPACITY:.5f}'
    for a, t in enumerate(turns):
        sub[f'T{a}'] = '[' + ',\n    '.join(hex(pack(t[i:i + BLOCK], 15)) for i in range(0, NSQ, BLOCK)) + ']'
    text = TEMPLATE
    for k, v in sub.items():
        check(text.count(f'@{k}@') == 1, 'template key ' + k)
        text = text.replace(f'@{k}@', str(v))
    return text


def main():
    say('Small corner quotient of the 4x4x4: 2 corner pieces with twist, 3 by position')
    say('Generated by lean/small_quotient_gen.py. Everything here is computed in exact integers, nothing is proven in Lean.')
    say()

    say('Quotient')
    check(NSQ * CLASS == NC and NSQ * CAPACITY == N4 and len(PLACED) * 9 == NSQ, 'sizes')
    gens = quarter_turns()
    turns = [turn_table(*g) for g in gens]
    check(reached(turns) == NSQ, 'all states are reached from the identity')
    say(f'  states: {NSQ}, all reached from the identity (state 0); each turn table is a bijection of order 4')
    say(f'  tracked places (cornergen.py numbering): {ORDER[:2]} with twist, {ORDER[2:5]} by position, {ORDER[5:]} not')
    proj = projection()
    check(set(Counter(proj).values()) == {CLASS}, 'classes have equal size')
    tables = [array('I', full_table(*turn_parts(*g))) for g in gens]
    for T, t in zip(tables, turns):
        check(all(proj[y] == t[x] for x, y in zip(proj, T)), 'the quotient commutes with the turns')
    say(f'  corner states per quotient state: {CLASS}; projection commutes with all 3 turns on all {NC} corner states')
    say(f'  positions per quotient state: {CAPACITY}')
    say()

    say('Axis elements by quarter turns q of the corners (rows q = 0..3) and cost 1, 2, 3')
    N = {m: multiplicities(m) for m, _ in JOBS}
    for m, _ in JOBS:
        say(f'  {m:4s} {[r[1:] for r in N[m]]}')
    say()

    found, verdict = {}, {}
    same = [notes_state(x) for x in range(NSQ)]
    for m, L in JOBS:
        cum = ball(N[m], L, turns)
        low, total = min(cum), sum(cum)
        found[m] = low, cum.index(low)
        verdict[m] = low < CAPACITY
        say(f'{m}, words of cost <= {L}')
        say(f'  fewest words in a state: {low}')
        say(f'  at state {cum.index(low)} (cubies {PLACED[cum.index(low) // 9]} at places {ORDER[:5]}); '
            f'states with this minimum: {cum.count(low)}')
        say(f'  minimum / positions per state = {low / CAPACITY:.7f}   -> ' + (
            f'below 1: some position needs {L + 1} or more moves' if verdict[m] else
            f'NOT below 1: this quotient does not prove {m} >= {L + 1}'))
        check(total == sum(spheres(axis_poly(4, m), L)[:L + 1]), 'total agrees with count_bounds.spheres')
        say(f'  sum over states: {total} = spheres() total')
        other = notes_ball(N[m], L)
        check(all(other[y] == w for y, w in zip(same, cum)), 'agrees with the notes in every state')
        say('  recount by the method of lower/optimal_quotient.md section 7: same value in every state')
        if (m, L) in EXPECTED:
            check(low == EXPECTED[m, L], 'minimum differs from optimal_quotient.md')
            say('  minimum equals the value given in lower/optimal_quotient.md')
        say()

    hard = found['BTM'][1]
    goals = [s for s, x in enumerate(proj) if x == hard]
    words, depth = shortest_words(tables, goals)
    state = corner_state_of_word()
    codes = [state(ws) for ws in words]
    check(len(set(codes)) == len(goals) == CLASS, 'one word for each corner state of the class')
    check(codes == goals and all(proj[s] == hard for s in codes), 'words lead to the class')
    check(all(0 <= n < 192 for ws in words for n in ws), 'letters')
    say(f'Words for the least-hit BTM state {hard}')
    say(f'  corner states in the class: {CLASS}; words: {len(words)}, leading to {len(set(codes))} distinct states of the class')
    say('  (each word evaluated with the tables of GodsNumber/Data.lean, as evalN does)')
    say(f'  shortest possible in quarter and half turns; lengths: '
        + ', '.join(f'{n} words of {l}' for l, n in sorted(Counter(map(len, words)).items())))
    say(f'  breadth-first search reached all {NC} corner states, farthest at {depth} turns')
    say()

    with open(OUT, 'w', encoding='utf-8') as f:
        f.write(lean_file(turns, found, hard, words))
    say('Summary')
    say('  every consistency check above passed')
    for m, L in JOBS:
        say(f'  {m} >= {L + 1}: ' + ('ratio below 1, bound follows' if verdict[m] else 'ratio above 1, NOT obtained from this quotient'))
    with open(LOG, 'w', encoding='utf-8') as f:
        f.write('\n'.join(LINES) + '\n')
    print('wrote', OUT)
    print('wrote', LOG)


if __name__ == '__main__':
    main()
