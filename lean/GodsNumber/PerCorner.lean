import GodsNumber.Main
import GodsNumber.Corner

/-! # The counting bound, one corner state at a time

Fix `t ∈ G`. The positions `act (t * wg w * cn x) start`, with `w`, `x` even, all have the corners of
`t`, and there are at least `(24!/2)^2 / 24^6` of them. An element of `Ball M d` that produces such a
position has the corners of `t` as well (`corner_eq`), so only that part of the ball counts. -/
namespace Cube4
open Equiv

open Classical in
/-- at least `(24!/2)^2 / 24^6` positions have the corner state of a given `t ∈ G` -/
theorem many_positions_corner {t : Gam} (ht : t ∈ G) :
    ∃ P : Finset State, (∀ s ∈ P, ∃ g ∈ G, (∀ i, g 0 i = t 0 i) ∧ s = act g start) ∧
      ((24).factorial / 2) ^ 2 ≤ 24 ^ 6 * P.card := by
  let A : Finset (Perm (Fin 24)) := Finset.univ.filter (· ∈ alternatingGroup (Fin 24))
  have hA : A.card = (24).factorial / 2 := by
    have h := card_alternatingGroup (α := Fin 24)
    rw [Fintype.card_fin, Fintype.card_subtype] at h
    rw [← h]
  let F : Perm (Fin 24) × Perm (Fin 24) → State := fun p => act (t * wg p.1 * cn p.2) start
  refine ⟨(A ×ˢ A).image F, ?_, ?_⟩
  · intro s hs
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hs
    simp only [Finset.mem_product, A, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    exact ⟨_, G.mul_mem (G.mul_mem ht (wg_mem _ hp.1)) (cn_mem _ hp.2),
      fun i => by simp [wg, cn], rfl⟩
  · have hc : (A ×ˢ A).card = ((24).factorial / 2) ^ 2 := by
      rw [Finset.card_product, hA, sq]
    rw [← hc]
    refine Finset.card_le_mul_card_image _ _ fun s hs => ?_
    obtain ⟨⟨w0, x0⟩, -, rfl⟩ := Finset.mem_image.1 hs
    refine le_trans ?_ (fibre x0)
    -- the fibre is determined by the centre permutation
    have key : ∀ p ∈ (A ×ˢ A).filter (fun p => F p = F (w0, x0)),
        p.1 = w0 ∧ ∀ i, face 3 (p.2⁻¹ i) = face 3 (x0⁻¹ i) := by
      rintro ⟨w, x⟩ hp
      have e := (Finset.mem_filter.1 hp).2
      have e1 : ∀ i, face 1 (w⁻¹ i) = face 1 (w0⁻¹ i) := fun i => by
        have := congrFun (congrFun e 1) (t 1 i); simpa [F, act, start, wg, cn, mul_inv_rev] using this
      have e2 : ∀ i, face 2 (w⁻¹ i) = face 2 (w0⁻¹ i) := fun i => by
        have := congrFun (congrFun e 2) (t 2 i); simpa [F, act, start, wg, cn, mul_inv_rev] using this
      have e3 : ∀ i, face 3 (x⁻¹ i) = face 3 (x0⁻¹ i) := fun i => by
        have := congrFun (congrFun e 3) (t 3 i); simpa [F, act, start, wg, cn, mul_inv_rev] using this
      have : w⁻¹ = w0⁻¹ := Equiv.ext fun i => wing_id _ _ (e1 i) (e2 i)
      exact ⟨inv_injective this, e3⟩
    refine Finset.card_le_card_of_injOn (fun p => p.2) (fun p hp => ?_) ?_
    · simpa using (key p hp).2
    · rintro ⟨w, x⟩ hp ⟨w', x'⟩ hp' (rfl : x = x')
      have k := key _ hp; have k' := key _ hp'
      simp only at k k'
      rw [k.1, k'.1]

/-- a position solvable in `d` moves is produced by an element of the ball of radius `d` -/
theorem ball_of_solvable (M : Metric) {d : ℕ} {g : Gam} (hg : g ∈ G) {sol : List Block}
    (ok : ∀ b ∈ sol, M.ok b.lo b.hi = true) (hsol : Solved (applyAll sol (act g start)))
    (len : sol.length ≤ d) : ∃ g', Ball M d g' ∧ act g' start = act g start := by
  obtain ⟨g', ρ, hb, hρ, e⟩ := normal_form M (sol.map Block.inv) fun b hb => by
    obtain ⟨b', hb', rfl⟩ := List.mem_map.1 hb; exact ok b' hb'
  rw [List.length_map] at hb
  rw [List.map_map] at e
  have hu : applyAll sol (act g start) = act (g' * ρ)⁻¹ (act g start) := by
    rw [applyAll_eq, ← e]; rfl
  rw [hu] at hsol
  have h1 := Solved.rot hρ hsol
  have h2 : act ρ (act (g' * ρ)⁻¹ (act g start)) = act (g'⁻¹ * g) start := by
    rw [← act_mul, ← act_mul]; congr 1; group
  rw [h2] at h1
  have h3 := solved_home (G.mul_mem (G.inv_mem (hb.mem_G M)) hg) h1
  have h4 : act g' (act (g'⁻¹ * g) start) = act g start := by rw [← act_mul]; simp
  rw [h3] at h4
  exact ⟨g', hb.mono M len, h4⟩

/-- **Per-corner counting bound.** Let `S` contain the ball of radius `d`. If too few elements of `S`
have the corner state of some `t ∈ G`, then a reachable position with that same corner state needs
more than `d` moves. -/
theorem lower_bound_corner' (M : Metric) (d : ℕ)
    (S : Finset Gam) (hS : ∀ g, Ball M d g → g ∈ S) (t : Gam) (ht : t ∈ G)
    (hd : 24 ^ 6 * (S.filter fun g => ∀ i : Fin 24, g 0 i = t 0 i).card <
      ((24).factorial / 2) ^ 2) :
    ∃ s, Reachable s ∧ (∀ i, s 0 i = act t start 0 i) ∧
      ∀ sol : List Block, (∀ b ∈ sol, M.ok b.lo b.hi = true) →
        Solved (applyAll sol s) → d < sol.length := by
  by_contra hc
  push Not at hc
  obtain ⟨P, p1, p2⟩ := many_positions_corner ht
  have sub : P ⊆ (S.filter fun g => ∀ i : Fin 24, g 0 i = t 0 i).image fun g => act g start := by
    intro s hs
    obtain ⟨g, hg, hgt, rfl⟩ := p1 s hs
    have hst : ∀ i, act g start 0 i = act t start 0 i := fun i => by
      have : g 0 = t 0 := Equiv.ext hgt
      simp only [act, this]
    obtain ⟨sol, ok, hsol, len⟩ := hc _ (reachable_of_G hg) hst
    obtain ⟨g', hb, e⟩ := ball_of_solvable M hg ok hsol len
    refine Finset.mem_image.2 ⟨g', Finset.mem_filter.2 ⟨hS _ hb, fun i => ?_⟩, e⟩
    rw [← hgt i]
    exact corner_eq (hb.mem_G M) hg (fun i => congrFun (congrFun e 0) i) i
  have h1 := (Finset.card_le_card sub).trans Finset.card_image_le
  have h2 := Nat.mul_le_mul_left (24 ^ 6) h1
  omega

/-- `lower_bound_corner'` without the information about the corners of the hard position -/
theorem lower_bound_corner (M : Metric) (d : ℕ)
    (S : Finset Gam) (hS : ∀ g, Ball M d g → g ∈ S) (t : Gam) (ht : t ∈ G)
    (hd : 24 ^ 6 * (S.filter fun g => ∀ i : Fin 24, g 0 i = t 0 i).card <
      ((24).factorial / 2) ^ 2) :
    ∃ s, Reachable s ∧ ∀ sol : List Block, (∀ b ∈ sol, M.ok b.lo b.hi = true) →
      Solved (applyAll sol s) → d < sol.length := by
  obtain ⟨s, h1, -, h2⟩ := lower_bound_corner' M d S hS t ht hd
  exact ⟨s, h1, h2⟩

end Cube4

#print axioms Cube4.lower_bound_corner'
#print axioms Cube4.lower_bound_corner
