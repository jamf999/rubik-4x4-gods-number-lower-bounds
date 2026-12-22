import GodsNumber.Upper

/-! # How axis turns act on corner stickers

Corner stickers (class 0) lie only in layers 0 and 3, so an axis element `w : Fr` acts on them
through its last coordinate `w.2.2` alone. `cornerNum` splits `num` by that coordinate. -/
namespace Cube4
open Equiv

/-- corner stickers only occupy the two outer layers -/
theorem corner_layer : ∀ a : Fin 3, ∀ i : Fin 24,
    lay a 0 i = 0 ∨ lay a 0 i = 3 := by decide +kernel

/-- on corners, `ft a w` depends only on `w.2.2` -/
theorem ft_corner (a : Fin 3) (w : Fr) (i : Fin 24) :
    ft a w 0 i = ft a (0, 0, w.2.2) 0 i := by
  simp only [ft, turn_apply, turnFun]
  rcases corner_layer a i with h | h <;> rw [h] <;> rfl

/-- number of non-trivial axis elements of cost `c` turning the corners by `q` quarter turns -/
def cornerNum (M : Metric) (q : Fin 4) (c : ℕ) : ℕ :=
  (Finset.univ.filter fun w : Fr => w ≠ 0 ∧ w.2.2 = q ∧ M.cost w = c).card

/-- the corner actions partition the axis elements of each cost -/
theorem cornerNum_sum (M : Metric) (c : ℕ) :
    cornerNum M 0 c + cornerNum M 1 c + cornerNum M 2 c + cornerNum M 3 c = num M c := by
  have h := Finset.card_eq_sum_card_fiberwise (f := fun w : Fr => w.2.2)
    (s := Finset.univ.filter fun w : Fr => w ≠ 0 ∧ M.cost w = c) (t := Finset.univ)
    (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))
  have e : ∀ q : Fin 4, ((Finset.univ.filter fun w : Fr => w ≠ 0 ∧ M.cost w = c).filter
      fun w => w.2.2 = q).card = cornerNum M q c := fun q => by
    unfold cornerNum
    rw [Finset.filter_filter]
    congr 1; ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  simp only [e, Fin.sum_univ_four] at h
  exact h.symm

/- The checks below need `btm` and `sstm`, which are defined in `GodsNumber.Main`.
They belong in a file that imports both `GodsNumber.Main` and this one.

theorem btm_cornerNum :
    cornerNum btm 0 1 = 9 ∧ cornerNum btm 0 2 = 6 ∧ cornerNum btm 0 3 = 0 ∧
    cornerNum btm 1 1 = 3 ∧ cornerNum btm 1 2 = 12 ∧ cornerNum btm 1 3 = 1 ∧
    cornerNum btm 2 1 = 3 ∧ cornerNum btm 2 2 = 13 ∧ cornerNum btm 2 3 = 0 ∧
    cornerNum btm 3 1 = 3 ∧ cornerNum btm 3 2 = 12 ∧ cornerNum btm 3 3 = 1 := by decide +kernel

theorem sstm_cornerNum :
    cornerNum sstm 0 1 = 6 ∧ cornerNum sstm 0 2 = 9 ∧ cornerNum sstm 0 3 = 0 ∧
    cornerNum sstm 1 1 = 2 ∧ cornerNum sstm 1 2 = 12 ∧ cornerNum sstm 1 3 = 2 ∧
    cornerNum sstm 2 1 = 2 ∧ cornerNum sstm 2 2 = 12 ∧ cornerNum sstm 2 3 = 2 ∧
    cornerNum sstm 3 1 = 2 ∧ cornerNum sstm 3 2 = 12 ∧ cornerNum sstm 3 3 = 2 := by decide +kernel
-/

end Cube4
