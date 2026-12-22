#!/usr/bin/env python3
"""Data for GodsNumber/KernelCover.lean: a quotient of the 3674160 corner states of the 4x4x4 (DBL corner fixed) with
15309 states, and words for the 240 corner states in its least-hit class.  Standard library only, exact integers.

Usage:  kernel_cover_gen.py            print the three Lean definitions (merge, patTurn, smallWords)
        kernel_cover_gen.py --check    recompute everything, test it, and compare it with the text of KernelCover.lean
Both take well under a minute and under 1 GB.  Nothing here is trusted: Lean checks every property that it uses.

The quotient.  The seven places for the moving corners get the colours 0 0 0 0 0 1 1.  A class remembers the colour of
the place of each cubie (21 patterns) and all twists (729 codes), so it holds 5! * 2! = 240 corner states.  Its number
is 729 * pattern + twist code, with the patterns in lexicographic order and the twist code of cornergen.py.
GodsNumber/PerCornerCover.lean uses the finer colours 0 0 0 0 1 2 2 (105 patterns); `merge` maps them to the 21.

A quarter turn permutes the 729 twist codes.  In Lean this is done with masks and shifts on numbers that hold 729 slots,
so it is taken apart into steps that change one or two base-3 digits of the code: see `steps` below.
"""
import os
import re
import sys
from array import array
from collections import Counter
from itertools import permutations

sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path[:0] = [HERE, os.path.join(HERE, '..', 'lower')]
from cornergen import NC, NT, PERMS, check, corner_num, full_table, quarter_turns, turn_parts  # noqa: E402
from count_bounds import N4, axis_poly, spheres  # noqa: E402
from small_quotient_gen import corner_state_of_word, shortest_words  # noqa: E402

LEAN = os.path.join(HERE, 'GodsNumber', 'KernelCover.lean')
FINE = sorted(set(permutations((0, 0, 0, 0, 1, 2, 2))))      # patterns of PerCornerCover.lean
PATS = sorted(set(permutations((0, 0, 0, 0, 0, 1, 1))))
NP = len(PATS)
NS = NP * NT
CLASS = NC // NS                                             # corner states per class
HARD = 3, 581                                                # pattern and twist code of the least-hit class
EXPECTED = 461030735735972222427378166911398018390542        # its words of cost at most 29 in BTM
SLOT = 160                                                   # bits per slot in the packed numbers


# ---------------------------------------------------------------- the quotient
def pattern_turns(pats, gens):
    """for each axis: pattern number -> pattern number after a quarter turn"""
    index = {p: i for i, p in enumerate(pats)}
    return [[index[tuple(p[x] for x in pos)] for p in pats] for pos, _ in gens]


def merge_table():
    index = {p: i for i, p in enumerate(PATS)}
    return [index[tuple(int(x == 2) for x in p)] for p in FINE]


# ---------------------------------------------------------------- the turns on twist codes, digit by digit
def digits(c):
    return [c // 3**i % 3 for i in range(6)]


def code(d):
    return sum(x * 3**i for i, x in enumerate(d))


def swap(i, j):
    def f(c):
        d = digits(c)
        d[i], d[j] = d[j], d[i]
        return code(d)
    return f


def add(i, k):
    def f(c):
        d = digits(c)
        d[i] = (d[i] + k) % 3
        return code(d)
    return f


def last(i):
    """exchange digit i with the seventh twist, which is minus the sum of the six digits"""
    def f(c):
        d = digits(c)
        d[i] = -sum(d) % 3
        return code(d)
    return f


# (quarter turn, half turn) for each axis, as in `quarter` and `half` in Lean; the last function is applied first
STEPS = [([swap(2, 3), swap(0, 2), swap(0, 1)], [swap(1, 2), swap(0, 3)]),
         ([add(5, 1), add(4, 2), add(1, 2), add(0, 1), swap(4, 5), swap(1, 5), swap(0, 1)], [swap(1, 4), swap(0, 5)]),
         ([add(4, 1), add(2, 1), add(0, 2), swap(0, 4), swap(0, 2), last(2)], [swap(2, 4), last(0)])]


def compose(fs):
    out = list(range(NT))
    for f in reversed(fs):
        out = [f(c) for c in out]
    return out


# ---------------------------------------------------------------- counting
def ball(metric, L, turns):
    """list over classes of the number of canonical words of cost <= L, and the largest number that occurs on the way"""
    N = corner_num(metric)
    back = []                                                # back[a][q][x] = x after 4-q quarter turns about a
    for t in turns:
        t2 = [t[x] for x in t]
        back.append((range(NS), [t[x] for x in t2], t2, t))
    delta = [1] + [0] * (NS - 1)
    before = {0: [delta] * 3}                                # before[n][a]: words of cost n, last axis not a (or empty)
    cum, top = delta, 0
    for n in range(1, L + 1):
        W = []
        for a in range(3):
            tot = [0] * NS
            for q in range(4):
                for c in range(1, min(3, n) + 1):
                    if N[q][c]:
                        k, src = N[q][c], before[n - c][a]
                        tot = [x + k * src[y] for x, y in zip(tot, back[a][q])]
            W.append(tot)
        before.pop(n - 3, None)
        before[n] = [[x + y for x, y in zip(W[(a + 1) % 3], W[(a + 2) % 3])] for a in range(3)]
        cum = [c + x + y for c, x, y in zip(cum, W[0], before[n][0])]
        top = max(top, max(cum), max(map(max, before[n])))
    check(sum(cum) == sum(spheres(axis_poly(4, metric), L)[:L + 1]), 'total agrees with count_bounds.spheres')
    return cum, top


# ---------------------------------------------------------------- Lean text
def rows(items, sep, indent, width=118):
    """items joined by commas, wrapped"""
    out, line = [], ''
    for i, s in enumerate(items):
        s += ',' if i + 1 < len(items) else ''
        if line and len(indent) + len(line) + len(sep) + len(s) > width:
            out.append(line)
            line = s
        else:
            line = line + sep + s if line else s
    return ('\n' + indent).join(out + [line])


def lean_defs(merge, turns, words):
    """name -> text of the Lean definition, without the doc comment"""
    return {
        'merge': 'def merge : List ℕ :=\n  [' + rows([str(x) for x in merge], ' ', '   ') + ']',
        'patTurn': 'def patTurn (a : Fin 3) : List ℕ := match a with\n'
                   + '\n'.join(f'  | {a} => {t}' for a, t in enumerate(turns)),
        'smallWords': 'def smallWords : List (List ℕ) :=\n  [' + rows([str(w) for w in words], ' ', '   ') + ']'}


def main(argv):
    if argv not in ([], ['--check']):
        raise SystemExit(__doc__)
    testing = bool(argv)
    say = print if testing else (lambda *_: None)
    gens = quarter_turns()
    parts = [turn_parts(*g) for g in gens]

    check(NS == 15309 and NS * CLASS == NC and CLASS == 240 and N4 % NS == 0, 'sizes')
    fine, turns, merge = pattern_turns(FINE, gens), pattern_turns(PATS, gens), merge_table()
    check(all(merge[fine[a][k]] == turns[a][merge[k]] for a in range(3) for k in range(len(FINE))), 'merge and turns')
    check(set(Counter(merge).values()) == {5}, 'five patterns merge into one')
    say(f'{NS} classes of {CLASS} corner states; merging the {len(FINE)} finer patterns commutes with the turns')

    goals = [NT * k + HARD[1] for k, p in enumerate(PERMS) if tuple(int(x > 4) for x in p) == PATS[HARD[0]]]
    words, depth = shortest_words([array('I', full_table(*p)) for p in parts], goals)
    state = corner_state_of_word()
    check(len(goals) == CLASS and [state(w) for w in words] == goals, 'one word for each corner state of the class')
    say(f'{len(words)} words for class {HARD}: letters ' + ', '.join(f'{n} x {l}' for l, n in sorted(Counter(map(len, words)).items()))
        + f' (each evaluated with the tables of Data.lean; search depth {depth})')
    defs = lean_defs(merge, turns, words)
    if not testing:
        print('\n\n'.join(defs.values()))
        return

    for a, (quarter, half) in enumerate(STEPS):
        Q = parts[a][1]
        check(compose(quarter) == Q and compose(half) == [Q[c] for c in Q], 'steps give the turn')
    say('the steps on single digits give the quarter and half turns on all 729 twist codes')
    full = [[NT * p + c for p in turns[a] for c in parts[a][1]] for a in range(3)]
    for metric, L in (('BTM', 29), ('SSTM', 32)):
        cum, top = ball(metric, L, full)
        low = min(cum)
        say(f'{metric}, cost at most {L}: fewest words {low} in class {divmod(cum.index(low), NT)}, '
            f'words / positions = {low / (N4 // NS):.4f}, largest count {top.bit_length()} bits')
        if metric == 'BTM':
            check((low, divmod(cum.index(low), NT)) == (EXPECTED, HARD) and low < N4 // NS, 'expected minimum')
            check(top.bit_length() + 6 < SLOT, 'slots are wide enough')

    with open(LEAN, encoding='utf-8') as f:
        text = f.read()
    for name, d in defs.items():
        check(text.count(d + '\n') == 1, f'{name} in KernelCover.lean differs from the generated text')
    check(len(re.findall(rf'= {EXPECTED} :=', text)) == 1, 'the value in KernelCover.lean')
    say('KernelCover.lean contains exactly this data and this value')


if __name__ == '__main__':
    main(sys.argv[1:])
