import Mathlib
import GodsNumber.Data

/-! # The 4x4x4 cube as a sticker model

A sticker is a pair `(c, i)`, `c : Fin 4` its class (0 corner, 1 wing, 2 the wing's other sticker,
3 centre), `i : Fin 24`.  `cell` places it on the surface of a 6x6x6 grid (exactly one coordinate in
`{0,5}`), and `rot_spec`, `lay_spec`, `face_spec` tie the tables to honest geometry. -/

namespace Cube4
open Equiv

abbrev Gam := Fin 4 → Perm (Fin 24)

def rotT (a : Nat) : Nat := match a with | 0 => rotT0 | 1 => rotT1 | _ => rotT2
def layT (a : Nat) : Nat := match a with | 0 => layT0 | 1 => layT1 | _ => layT2
def rotN (a c i : Nat) : Nat := (rotT a >>> (5 * (24 * c + i))) % 32
def layN (a c i : Nat) : Nat := (layT a >>> (2 * (24 * c + i))) % 4
def faceN (c i : Nat) : Nat := (faceT >>> (3 * (24 * c + i))) % 8
def cellN (c i : Nat) : Nat := (cellT >>> (8 * (24 * c + i))) % 256

/-- quarter turn of the whole cube about axis `a`, on stickers of class `c` -/
def r (a : Fin 3) (c : Fin 4) (i : Fin 24) : Fin 24 := ⟨rotN a c i % 24, Nat.mod_lt _ (by decide)⟩
/-- layer (0..3) of a sticker along axis `a` -/
def lay (a : Fin 3) (c : Fin 4) (i : Fin 24) : Fin 4 := ⟨layN a c i, Nat.mod_lt _ (by decide)⟩
/-- the face (0..5) a sticker lies on -/
def face (c : Fin 4) (i : Fin 24) : Fin 6 := ⟨faceN c i % 6, Nat.mod_lt _ (by decide)⟩
def tw (i : Fin 24) : Fin 24 := ⟨((twT >>> (5 * i.val)) % 32) % 24, Nat.mod_lt _ (by decide)⟩

/-- grid coordinate `k` of a sticker, in `0..5` -/
def coord (k : Fin 3) (c : Fin 4) (i : Fin 24) : Nat := cellN c i / 6 ^ k.val % 6

/-! ## Geometry checks: the tables really are the 4x4x4 cube -/
theorem cell_inj : ∀ c c' : Fin 4, ∀ i i' : Fin 24, cellN c i = cellN c' i' → c = c' ∧ i = i' := by
  decide +kernel
/-- each sticker has exactly one coordinate in `{0,5}` (there are 96 such cells, and 96 stickers) -/
theorem cell_shell : ∀ c : Fin 4, ∀ i : Fin 24, cellN c i < 216 ∧
    ((Finset.univ : Finset (Fin 3)).filter fun k => coord k c i = 0 ∨ coord k c i = 5).card = 1 := by
  decide +kernel
/-- `r a` is the rotation `(x_b, x_c) ↦ (5 - x_c, x_b)` fixing `x_a`, where `b = a+1`, `c = a+2` -/
theorem rot_spec : ∀ a : Fin 3, ∀ c : Fin 4, ∀ i : Fin 24,
    coord a c (r a c i) = coord a c i ∧ coord (a + 1) c (r a c i) = 5 - coord (a + 2) c i ∧
    coord (a + 2) c (r a c i) = coord (a + 1) c i := by decide +kernel
theorem lay_spec : ∀ a : Fin 3, ∀ c : Fin 4, ∀ i : Fin 24,
    (lay a c i).val = min (max (coord a c i) 1) 4 - 1 := by decide +kernel
/-- face `2a` is `x_a = 0`, face `2a+1` is `x_a = 5` -/
theorem face_spec : ∀ a : Fin 3, ∀ c : Fin 4, ∀ i : Fin 24,
    ((face c i).val = 2 * a.val ↔ coord a c i = 0) ∧ ((face c i).val = 2 * a.val + 1 ↔ coord a c i = 5) := by
  decide +kernel

/-! ## Turns -/
theorem lay_r : ∀ a c i, lay a c (r a c i) = lay a c i := by decide +kernel
theorem r_add : ∀ (a : Fin 3) (c : Fin 4) (i : Fin 24) (x y : Fin 4),
    (r a c)^[(x + y).val] i = (r a c)^[x.val] ((r a c)^[y.val] i) := by decide +kernel

theorem lay_iter (a c) (n : Nat) (i) : lay a c ((r a c)^[n] i) = lay a c i := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, ih, lay_r]

/-- layer `l` along axis `a` is turned by `v l` quarter turns -/
def turnFun (a : Fin 3) (v : Fin 4 → Fin 4) (c : Fin 4) (i : Fin 24) : Fin 24 :=
  (r a c)^[(v (lay a c i)).val] i

theorem turnFun_add (a u v c i) : turnFun a (u + v) c i = turnFun a u c (turnFun a v c i) := by
  unfold turnFun; rw [lay_iter, Pi.add_apply, r_add]
theorem turnFun_zero (a c i) : turnFun a 0 c i = i := rfl

def turn (a : Fin 3) (v : Fin 4 → Fin 4) : Gam := fun c =>
  { toFun := turnFun a v c
    invFun := turnFun a (-v) c
    left_inv := fun i => by rw [← turnFun_add, neg_add_cancel, turnFun_zero]
    right_inv := fun i => by rw [← turnFun_add, add_neg_cancel, turnFun_zero] }

theorem turn_apply (a v c i) : turn a v c i = turnFun a v c i := rfl
theorem turn_add (a u v) : turn a (u + v) = turn a u * turn a v := by
  funext c; ext i; simp [turn_apply, turnFun_add]
theorem turn_zero (a) : turn a 0 = 1 := by funext c; ext i; simp [turn_apply, turnFun_zero]
theorem turn_neg (a v) : turn a (-v) = (turn a v)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← turn_add, neg_add_cancel, turn_zero]

/-! ## Moves, states, solved -/
/-- turn the contiguous layers `lo..hi` along `axis` by `t` quarter turns -/
structure Block where
  axis : Fin 3
  lo : Fin 4
  hi : Fin 4
  t : Fin 4
def Block.vec (b : Block) : Fin 4 → Fin 4 := fun l => if b.lo ≤ l ∧ l ≤ b.hi then b.t else 0
def Block.perm (b : Block) : Gam := turn b.axis b.vec
def Block.inv (b : Block) : Block := { b with t := -b.t }

abbrev State := Fin 4 → Fin 24 → Fin 6
def act (g : Gam) (s : State) : State := fun c i => s c ((g c)⁻¹ i)
def applyAll (bs : List Block) (s : State) : State := bs.foldl (fun s b => act b.perm s) s
def start : State := face
/-- every face shows a single colour (whatever the orientation of the cube in space) -/
def Solved (s : State) : Prop := ∀ c i c' i', face c i = face c' i' → s c i = s c' i'

theorem act_mul (g h s) : act (g * h) s = act g (act h s) := by
  funext c i; simp [act, mul_inv_rev]
theorem act_one (s) : act 1 s = s := by funext c i; simp [act]

theorem Block.inv_perm (b : Block) : b.inv.perm = b.perm⁻¹ := by
  obtain ⟨a, lo, hi, t⟩ := b
  unfold Block.perm; rw [← turn_neg]
  change turn a _ = turn a _
  congr 1; funext l
  change (if lo ≤ l ∧ l ≤ hi then -t else 0) = -(if lo ≤ l ∧ l ≤ hi then t else 0)
  split_ifs <;> simp

theorem applyAll_eq (bs : List Block) (s : State) :
    applyAll bs s = act ((bs.map fun b => b.inv.perm).prod)⁻¹ s := by
  induction bs generalizing s with
  | nil => simp [applyAll, act_one]
  | cons b bs ih =>
    have : applyAll (b :: bs) s = applyAll bs (act b.perm s) := rfl
    rw [this, ih, ← act_mul, List.map_cons, List.prod_cons, mul_inv_rev, Block.inv_perm, inv_inv]

end Cube4
