"""Remark 3.6 for small windows: an independent check of the program lower/shortlex.cpp of the project.

usage: python3 windows.py K        (K = 3 or 4; the number in the paper, K = 6, needs the C++ program)

Every position at distance d is reached by exactly one ShortLex-least sequence of d moves.  Each part of K consecutive
moves of that sequence is ShortLex-least among the sequences for the same group element, and the first K moves are even
ShortLex-least among those that give the same position.  The sequences with these two properties are counted.
"""
import sys
from fractions import Fraction

import numpy as np

import cube
from cube import INDEX, N, PLACES

K = int(sys.argv[1])
MOVES = []                                                  # the 54 moves, as maps on places, in the order of the project
for a in range(3):
    for i in range(3):
        for j in range(i, 3 if i == 0 else 2 + (i > 0)):
            for t in (1, 2, 3):
                v = [t if i <= l <= j else 0 for l in range(4)]
                f = np.arange(96)
                for l in (1, 2, 3):
                    for _ in range((v[l] - v[0]) % 4):
                        f = np.array([INDEX[cube.turn(p, a, l)] for p in PLACES])[f]
                MOVES.append(f)
MOVES = np.array(MOVES, np.uint8)
assert len(np.unique(MOVES, axis=0)) == len(MOVES) == 54
KINDS = np.array([{"corner": 0, "wing": 1, "centre": 2}[cube.kind(p)] for p in PLACES])
PIECES, CENTRES = np.flatnonzero(KINDS < 2), np.flatnonzero(KINDS == 2)
FACE = np.array([2 * cube.face(p)[0] + cube.face(p)[1] // 5 for p in PLACES], np.uint8)


def group_key(f):
    return np.ascontiguousarray(f).view("V96").ravel()


def position_key(f):
    """images of all corner and wing stickers, and the colours of the 24 centre places"""
    colour = np.empty((len(f), 96), np.uint8)
    np.put_along_axis(colour, f[:, CENTRES].astype(np.int64), np.broadcast_to(FACE[CENTRES], (len(f), 24)), 1)
    return np.ascontiguousarray(np.hstack([f[:, PIECES], colour[:, CENTRES]])).view("V96").ravel()


def first_occurrences(key, known, new):
    """which of the new maps differ from all known ones and from all earlier new ones"""
    keys = np.concatenate([key(f) for f in known + [new]])
    _, first = np.unique(keys, return_index=True)
    keep = np.zeros(len(keys), bool)
    keep[first] = True
    return keep[len(keys) - len(new):]


# level d: the group-irreducible words of d moves in lexicographic order; code in base 54, map on places, index of the
# word without its first move, and ok = all beginnings are irreducible also as positions
level = [dict(code=np.zeros(1, np.int64), map=np.arange(96, dtype=np.uint8)[None, :], ok=np.ones(1, bool))]
for d in range(K):
    L = level[d]
    prefix, move = np.repeat(np.arange(len(L["code"])), 54), np.tile(np.arange(54), len(L["code"]))
    code = L["code"][prefix] * 54 + move
    if d:                                                   # the word without its first move must be irreducible
        suffix = code % 54**d
        at = np.minimum(np.searchsorted(L["code"], suffix), len(L["code"]) - 1)
        good = L["code"][at] == suffix
        prefix, move, code = prefix[good], move[good], code[good]
    maps = np.take_along_axis(MOVES[move], L["map"][prefix].astype(np.int64), 1)
    known = [level[k]["map"] for k in range(max(0, d - 1), d + 1)]
    position = first_occurrences(position_key, known, maps)
    group = first_occurrences(group_key, known, maps)
    print("length %d: irreducible as positions %d, as group elements %d" % (d + 1, position.sum(), group.sum()), flush=True)
    assert group[position].all()
    level.append(dict(code=code[group], map=maps[group] if d + 1 < K else None, prefix=prefix[group], ok=L["ok"][prefix[group]] & position[group]))
total = [int(L["ok"].sum()) for L in level]
# transfer matrix on the words of K-1 moves
J, last = level[K - 1], level[K]
to = np.searchsorted(J["code"], last["code"] % 54**(K - 1))
f = np.ones(len(J["code"]))
for d in range(K, 31):
    total_d = f[to][last["ok"]].sum()
    if d > K:
        total.append(total_d)
    f = np.bincount(last["prefix"], f[to], len(f))
for d in (29, 30):
    print("K=%d d=%d: sequences / positions <= %.5f, growth %.4f" % (K, d, sum(total[:d + 1]) / float(N), total[d] / total[d - 1]))
print("without windows: R_29 = %.5f, R_30 = %.5f" % tuple(float(Fraction(cube.total_words("BTM", d), N)) for d in (29, 30)))
