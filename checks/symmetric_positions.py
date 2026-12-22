"""Section 9.2: the positions that are invariant under all 48 symmetries, with solutions of at most 26 block turns.

usage: python3 symmetric_positions.py
"""
import numpy as np

import cube
from corner_counts import symmetry_maps
from cube import INDEX, PLACES

# Sequences from the search in symmetry/ of the project.  R, L, U, D, F, B turn the outer layers, small letters the inner
# layer next to them, Rw etc. both, and Mw, Ew, Sw the two inner layers in the direction of L, D, F.
FLIP = "U R2 F B R B2 R U2 L B2 R U' D' R2 F R' L B2 U2 F2"
SEQUENCES = ["", FLIP, "Mw2 Ew2 Sw2", FLIP + " Mw2 Ew2 Sw2", "r2 Ew Sw2 Ew' r2 Sw2", FLIP + " r2 Ew Sw2 Ew' r2 Sw2", "l2 d2 Sw2 u2 r2", FLIP + " l2 d2 Sw2 u2 r2"]
AXIS = {"L": (0, 1), "R": (0, -1), "D": (1, 1), "U": (1, -1), "B": (2, 1), "F": (2, -1), "M": (0, 1), "E": (1, 1), "S": (2, -1)}


def block(name):
    """axis, layers and direction of a move without its exponent"""
    a, direction = AXIS[name[0].upper()]
    if name[0] in "MES":
        return a, (1, 2), direction
    outer, inner = (0, 1) if direction == 1 else (3, 2)
    return a, (inner,) if name.islower() else (outer, inner) if name.endswith("w") else (outer,), direction


def solve_state(sequence):
    """colours of the 96 places after the sequence is applied to the solved cube"""
    s = np.array([2 * cube.face(p)[0] + cube.face(p)[1] // 5 for p in PLACES])
    for move in sequence.split():
        name = move.rstrip("2'")
        a, layers, direction = block(name)
        for _ in range({"": 1, "2": 2, "'": 3}[move[len(name):]] * direction % 4):
            for l in layers:
                new = s.copy()
                new[[INDEX[cube.turn(p, a, l)] for p in PLACES]] = s
                s = new
    return s


def symmetries():
    """the 48 symmetries as pairs (map on places, map on faces)"""
    gens = [lambda p, a=a: cube.rotate(p, a) for a in range(3)] + [lambda p: (p[1], p[0], p[2])]
    gens = [np.array([INDEX[g(p)] for p in PLACES]) for g in gens]
    face = np.array([2 * cube.face(p)[0] + cube.face(p)[1] // 5 for p in PLACES])
    seen, todo = {tuple(range(96))}, [np.arange(96)]
    for f in todo:
        for g in gens:
            h = g[f]
            if tuple(h) not in seen:
                seen.add(tuple(h))
                todo.append(h)
    assert len(todo) == 48
    return [(f, np.array([face[f[np.flatnonzero(face == k)[0]]] for k in range(6)])) for f in todo]


def main():
    fixed = np.ones(cube.NC, bool)
    for m in symmetry_maps()[:4]:
        fixed &= m == np.arange(cube.NC)
    print("corner states that are invariant under all 48 symmetries:", np.flatnonzero(fixed).tolist(), "(0 is the solved state)")
    group = symmetries()
    # Such a position therefore has solved corners, and wings and centres that commute with the symmetries.
    wing = [frozenset(INDEX[q] for q in PLACES if cube.piece(q) == cube.piece(p)) for p in PLACES if cube.kind(p) == "wing"]
    wing = sorted(set(wing), key=min)
    # an equivariant map is determined by the image of one wing, which every symmetry that fixes the wing has to fix
    fix = [f for f, _ in group if frozenset(f[list(wing[0])]) == wing[0]]
    images = [w for w in wing if all(frozenset(f[list(w)]) == w for f in fix)]
    centre = next(i for i, p in enumerate(PLACES) if cube.kind(p) == "centre")
    colours = [k for k in range(6) if all(c[k] == k for f, c in group if f[centre] == centre)]
    print("arrangements of the wings that commute with the symmetries: %d, colourings of the centres: %d" % (len(images), len(colours)))
    found = set()
    for sequence in SEQUENCES:
        s = solve_state(sequence)
        for f, colour in group:
            image = np.empty(96, int)
            image[f] = colour[s]
            assert (image == s).all()
        found.add(tuple(s))
        print("  %2d block turns: %s" % (len(sequence.split()), sequence or "(solved)"))
    print("different positions:", len(found))


if __name__ == "__main__":
    main()
