# Feasibility test: BTM depth-29 count on the 15309-state quotient (21 patterns x 729 twist codes) with packed naturals.
# A vector is 21 rows; a row is one Nat with 729 slots of w bits. A turn = row permutation + a few mask-and-shift steps.
# usage: packed.py DEPTH  -> simulates in Python, compares with the plain recurrence, writes packed_DEPTH.lean (no imports)
import sys; sys.dont_write_bytecode = True
sys.path[:0] = ['/Users/ethanstanwood/Rubix Cube proofs/lean', '/Users/ethanstanwood/Rubix Cube proofs/lower']
from itertools import permutations
from cornergen import quarter_turns, turn_parts, corner_num
from count_bounds import N4
D = int(sys.argv[1]); w = 160; ALL = range(729)
gens = quarter_turns(); pats = sorted(set(permutations((0,0,0,0,0,1,1)))); ix = {p: i for i, p in enumerate(pats)}
P = [[ix[tuple(p[x] for x in pos)] for p in pats] for pos, _ in gens]; Q = [turn_parts(*g)[1] for g in gens]
dig = lambda c: [c // 3**i % 3 for i in range(6)]; cod = lambda d: sum(x * 3**i for i, x in enumerate(d))
def swap(i, j):
    def f(c): d = dig(c); d[i], d[j] = d[j], d[i]; return cod(d)
    return [f(c) for c in ALL]
def add(i, k):
    def f(c): d = dig(c); d[i] = (d[i] + k) % 3; return cod(d)
    return [f(c) for c in ALL]
def shear(i):                                      # digit i <-> the dependent seventh digit
    def f(c): d = dig(c); d[i] = -sum(d) % 3; return cod(d)
    return [f(c) for c in ALL]
T1 = [[swap(0,1), swap(0,2), swap(2,3)],
      [swap(0,1), swap(1,5), swap(4,5), add(0,1), add(1,2), add(4,2), add(5,1)],
      [shear(2), swap(0,2), swap(0,4), add(0,2), add(2,1), add(4,1)]]
T2 = [[swap(0,3), swap(1,2)], [swap(0,5), swap(1,4)], [shear(0), swap(2,4)]]
def comp(fs):
    r = list(ALL)
    for f in fs: r = [f[x] for x in r]
    return r
for a in range(3): assert comp(T1[a]) == Q[a] and comp(T2[a]) == [Q[a][x] for x in Q[a]]
one = (1 << w) - 1
def prog(f):                                       # (stay mask, [(mask, up)], [(mask, down)])
    cl = {}
    for c in ALL: cl[f[c] - c] = cl.get(f[c] - c, 0) | one << (w * c)
    return cl.pop(0, 0), [(m, w*k) for k, m in sorted(cl.items()) if k > 0], [(m, -w*k) for k, m in sorted(cl.items()) if k < 0]
G1 = [[prog(f) for f in fs] for fs in T1]; G2 = [[prog(f) for f in fs] for fs in T2]
print('mask-and-shift classes per quarter turn', [sum(1+len(u)+len(d) for _, u, d in g) for g in G1], 'half turn', [sum(1+len(u)+len(d) for _, u, d in g) for g in G2])
src1 = [[P[a].index(k) for k in range(21)] for a in range(3)]
src2 = [[src1[a][x] for x in src1[a]] for a in range(3)]
def run(g, v):
    for st, up, dn in g: v = (v & st) + sum((v & m) << s for m, s in up) + sum((v & m) >> s for m, s in dn)
    return v
N = corner_num('BTM'); assert N[1] == N[3]
z = [0]*21; e = [1] + [0]*20; B = [[e]*3, [z]*3, [z]*3]; ball = e
for n in range(D):
    E = []
    for a in range(3):
        b1, b2, b3 = B[0][a], B[1][a], B[2][a]
        mix = lambda q: [N[q][1]*x + N[q][2]*y + N[q][3]*u for x, y, u in zip(b1, b2, b3)]
        B0, B1, B2 = mix(0), mix(1), mix(2)
        W = [run(G1[a], B1[k]) for k in src1[a]]; H = [x + y for x, y in zip(B2, W)]
        E.append([x + y + run(G2[a], H[k]) for x, y, k in zip(B0, W, src2[a])])
    B = [[[x + y for x, y in zip(E[(a+1)%3], E[(a+2)%3])] for a in range(3)], B[0], B[1]]
    ball = [b + x + y + u for b, x, y, u in zip(ball, *E)]
vals = [ball[k] >> (w*c) & one for k in range(21) for c in ALL]; lo = min(vals); hard = vals.index(lo)
print('depth', D, 'min', lo, 'at', hard, 'ratio', lo / (N4 // 15309))
if D == 29: assert (lo, hard) == (461030735735972222427378166911398018390542, 2768)      # exact15309.py
pr = lambda g: '[' + ', '.join('⟨%s, [%s], [%s]⟩' % (hex(s), ', '.join(f'({hex(m)}, {k})' for m, k in u), ', '.join(f'({hex(m)}, {k})' for m, k in d)) for s, u, d in g) + ']'
open(f'packed_{D}.lean', 'w').write(f'''structure Prog where
  stay : Nat
  ups : List (Nat × Nat)
  downs : List (Nat × Nat)
def seqNat {{β : Type}} (n : Nat) (k : Nat → β) : β := Nat.rec (k 0) (fun m _ => k (Nat.succ m)) n
def upSum (v : Nat) : List (Nat × Nat) → Nat → Nat
  | [], r => r
  | (m, s) :: l, r => upSum v l (Nat.add r (Nat.shiftLeft (Nat.land v m) s))
def downSum (v : Nat) : List (Nat × Nat) → Nat → Nat
  | [], r => r
  | (m, s) :: l, r => downSum v l (Nat.add r (Nat.shiftRight (Nat.land v m) s))
def runP : List Prog → Nat → Nat
  | [], v => v
  | p :: ps, v => seqNat v fun v => runP ps (downSum v p.downs (upSum v p.ups (Nat.land v p.stay)))
def turnP (g : List Prog) (src : List Nat) (V : List Nat) : List Nat := src.map fun k => runP g (V.getD k 0)
def add2 (u v : List Nat) : List Nat := List.zipWith Nat.add u v
def mix (n1 n2 n3 : Nat) (b1 b2 b3 : List Nat) : List Nat :=
  add2 (b1.map (Nat.mul n1)) (add2 (b2.map (Nat.mul n2)) (b3.map (Nat.mul n3)))
def forceL {{β : Type}} : List Nat → (List Nat → β) → β
  | [], k => k []
  | a :: l, k => seqNat a fun a => forceL l fun l => k (a :: l)
/-- words of the next cost ending on one axis: `B0 + W + T²(B2 + W)`, `W = T(B1)`; quarter turns 1 and 3 have equal multiplicities -/
def ending (g1 g2 : List Prog) (s1 s2 b1 b2 b3 : List Nat) {{β : Type}} (k : List Nat → β) : β :=
  forceL (mix 3 12 1 b1 b2 b3) fun B1 => forceL (turnP g1 s1 B1) fun W =>
  forceL (add2 (mix 3 13 0 b1 b2 b3) W) fun H => forceL (add2 (add2 (mix 9 6 0 b1 b2 b3) W) (turnP g2 s2 H)) k
''' + ''.join(f'def g1{a} : List Prog := {pr(G1[a])}\ndef g2{a} : List Prog := {pr(G2[a])}\n' for a in range(3)) + f'''
def loop : Nat → (x1 y1 z1 x2 y2 z2 x3 y3 z3 ball : List Nat) → List Nat
  | 0, _, _, _, _, _, _, _, _, _, ball => ball
  | n + 1, x1, y1, z1, x2, y2, z2, x3, y3, z3, ball =>
    ending g10 g20 {src1[0]} {src2[0]} x1 x2 x3 fun X =>
    ending g11 g21 {src1[1]} {src2[1]} y1 y2 y3 fun Y =>
    ending g12 g22 {src1[2]} {src2[2]} z1 z2 z3 fun Z =>
    forceL (add2 Y Z) fun yz => forceL (add2 X Z) fun xz => forceL (add2 X Y) fun xy =>
    forceL (add2 ball (add2 X yz)) fun ball => loop n yz xz xy x1 y1 z1 x2 y2 z2 ball
def zero : List Nat := List.replicate 21 0
def one : List Nat := 1 :: List.replicate 20 0
def count (d x : Nat) : Nat := Nat.mod (Nat.shiftRight ((loop d one one one zero zero zero zero zero zero one).getD (x / 729) 0) ({w} * (x % 729))) (2 ^ {w})
theorem value : count {D} {hard} = {lo} := by decide +kernel
''' + ('''theorem small : 24 ^ 6 * count 29 2768 < 240 * 620448401733239439360000 ^ 2 := by rw [value]; decide +kernel
''' if D == 29 else '') + '#print axioms value\n')
