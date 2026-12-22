import GodsNumber.Lower

/-! # God's number of the 4x4x4: proven lower bounds -/
namespace Cube4
open Equiv

theorem Ball.mem_G (M : Metric) {d g} (h : Ball M d g) : g ∈ G := by
  have hf : ∀ a w, ft a w ∈ G := fun a w => Subgroup.subset_closure ⟨a, w, rfl⟩
  rcases h with rfl | ⟨n, -, a, h⟩
  · exact G.one_mem
  · induction h with
    | first a w _ => exact hf a w
    | step n b g a w _ _ _ ih => exact G.mul_mem ih (hf a w)

/-! ## Rotations keep solved cubes solved; a solved cube with the DBL corner home is `start` -/
theorem face_rot : ∀ b : Fin 3, ∀ c c' : Fin 4, ∀ i i' : Fin 24, face c i = face c' i' →
    face c (r b c (r b c (r b c i))) = face c' (r b c' (r b c' (r b c' i'))) := by decide +kernel

theorem Solved.rot {ρ} (h : Rot ρ) {u} (hu : Solved u) : Solved (act ρ u) := by
  induction h with
  | one => rwa [act_one]
  | step b ρ _ ih =>
    rw [act_mul]
    intro c i c' i' e
    have hi : ∀ c i, (whole b 1 c)⁻¹ i = r b c (r b c (r b c i)) := fun c i => by
      have : (whole b 1)⁻¹ = turn b (-fun _ => 1) := (turn_neg _ _).symm
      rw [← Pi.inv_apply, this]; rfl
    simp only [act] at ih ⊢
    rw [hi, hi]
    exact ih _ _ _ _ (face_rot b c c' i i' e)

theorem near_dbl : ∀ c : Fin 4, ∀ i : Fin 24, (face c i).val % 2 = 0 →
    ∃ j : Fin 24, dbl j ∧ face 0 j = face c i := by decide +kernel
theorem near_corner : ∀ c : Fin 4, ∀ i : Fin 24, ∃ j : Fin 24, face 0 j = face c i ∧
    (face 0 (tw j)).val % 2 = 0 ∧ (face 0 (tw (tw j))).val % 2 = 0 := by decide +kernel
theorem third_face : ∀ j k : Fin 24, face 0 (tw k) = face 0 (tw j) →
    face 0 (tw (tw k)) = face 0 (tw (tw j)) → face 0 k = face 0 j := by decide +kernel

theorem solved_home {h} (hh : h ∈ G) (hs : Solved (act h start)) : act h start = start := by
  have hi := G.inv_mem hh
  have s1 : ∀ c i, (face c i).val % 2 = 0 → act h start c i = face c i := fun c i e => by
    obtain ⟨j, hj, hf⟩ := near_dbl c i e
    rw [← hs 0 j c i hf, ← hf]
    show face 0 ((h 0)⁻¹ j) = face 0 j
    have := G_dbl hi j hj
    rw [Pi.inv_apply] at this; rw [this]
  funext c i
  obtain ⟨j, hf, e1, e2⟩ := near_corner c i
  show act h start c i = face c i
  rw [← hs 0 j c i hf, ← hf]
  have t := fun i => G_tw hi i
  simp only [Pi.inv_apply] at t
  refine third_face j ((h 0)⁻¹ j) ?_ ?_
  · rw [← t]; exact s1 0 _ e1
  · rw [← t, ← t]; exact s1 0 _ e2

/-! ## Reachable positions -/
/-- positions obtained from the solved cube by turning single layers -/
def Reachable (s : State) : Prop := ∃ bs : List Block, (∀ b ∈ bs, b.lo = b.hi) ∧ s = applyAll bs start

theorem single (a : Fin 3) (l t : Fin 4) :
    (Block.mk a l l t).perm = turn a fun k => if k = l then t else 0 := by
  unfold Block.perm; congr 1; funext k
  simp only [Block.vec]; congr 1; exact propext ⟨fun h => le_antisymm h.2 h.1, fun h => ⟨h.ge, h.le⟩⟩

theorem G_words {g} (hg : g ∈ G) : ∃ bs : List Block, (∀ b ∈ bs, b.lo = b.hi) ∧ (bs.map Block.perm).prod = g := by
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨a, ⟨p, q, r⟩, rfl⟩ := hx
    refine ⟨[⟨a, 1, 1, p⟩, ⟨a, 2, 2, q⟩, ⟨a, 3, 3, r⟩], by simp, ?_⟩
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, single, ← turn_add, ft]
    congr 1; funext l; fin_cases l <;> simp [toV]
  | one => exact ⟨[], by simp, rfl⟩
  | mul x y _ _ hx hy =>
    obtain ⟨a, ha, rfl⟩ := hx; obtain ⟨b, hb, rfl⟩ := hy
    exact ⟨a ++ b, fun z hz => (List.mem_append.1 hz).elim (ha z) (hb z), by simp⟩
  | inv x _ hx =>
    obtain ⟨a, ha, rfl⟩ := hx
    refine ⟨(a.map Block.inv).reverse, fun z hz => ?_, ?_⟩
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hz); exact ha b hb
    · rw [List.prod_inv_reverse, List.map_reverse, List.map_map, List.map_map]
      congr 2; exact List.map_congr_left fun b _ => b.inv_perm

theorem Block.inv_inv (b : Block) : b.inv.inv = b := by
  obtain ⟨a, lo, hi, t⟩ := b; simp [Block.inv]

theorem reachable_of_G {g} (hg : g ∈ G) : Reachable (act g start) := by
  obtain ⟨bs, h1, h2⟩ := G_words (G.inv_mem hg)
  refine ⟨bs.map Block.inv, fun z hz => ?_, ?_⟩
  · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hz; exact h1 b hb
  · rw [applyAll_eq, List.map_map]
    have : ((fun b : Block => b.inv.perm) ∘ Block.inv) = Block.perm := by funext b; simp [Block.inv_inv]
    rw [this, h2, _root_.inv_inv]

open Classical in
/-- If the counting bound for `d` moves is too small, some reachable position needs more than `d`. -/
theorem lower_bound (M : Metric) (d : ℕ)
    (hd : 24 ^ 6 * ballBound (num M 1) (num M 2) (num M 3) d < 3674160 * ((24).factorial / 2) ^ 2) :
    ∃ s, Reachable s ∧ ∀ sol : List Block, (∀ b ∈ sol, M.ok b.lo b.hi = true) →
      Solved (applyAll sol s) → d < sol.length := by
  by_contra hc
  push Not at hc
  obtain ⟨P, p1, p2⟩ := many_positions
  obtain ⟨S, c1, c2⟩ := ball_cover M d
  have sub : P ⊆ S.image fun g => act g start := by
    intro s hs
    obtain ⟨g, hg, rfl⟩ := p1 s hs
    obtain ⟨sol, ok, hsol, len⟩ := hc _ (reachable_of_G hg)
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
    refine Finset.mem_image.2 ⟨g', c2 _ (hb.mono M len), ?_⟩
    have h4 : act g' (act (g'⁻¹ * g) start) = act g start := by rw [← act_mul]; simp
    rwa [h3] at h4
  have h1 := (Finset.card_le_card sub).trans (Finset.card_image_le.trans c1)
  have h2 := Nat.mul_le_mul_left (24 ^ 6) h1
  omega

/-! ## The three metrics -/
def costOf (T : ℕ) (w : Fr) : ℕ := (T >>> (2 * (w.1.val + 4 * w.2.1.val + 16 * w.2.2.val))) % 4

/-- single-slice turns: any one layer -/
def sstm : Metric where
  ok lo hi := decide (lo = hi)
  cost := costOf 141805413178369561106399957936809552212
  cost_zero := by decide +kernel
  cost_le := by decide +kernel
  cost_add := by decide +kernel
  cost_move := by decide +kernel

/-- outer-block turns: any block containing an outer layer (R, Rw, 3Rw, ...) -/
def obtm : Metric where
  ok lo hi := decide (lo ≤ hi ∧ (lo = 0 ∨ hi = 3))
  cost := costOf 140809796915861787445835083237402016424
  cost_zero := by decide +kernel
  cost_le := by decide +kernel
  cost_add := by decide +kernel
  cost_move := by decide +kernel

/-- block turns: any contiguous block of layers -/
def btm : Metric where
  ok lo hi := decide (lo ≤ hi)
  cost := costOf 140475860662791535609056546553947858260
  cost_zero := by decide +kernel
  cost_le := by decide +kernel
  cost_add := by decide +kernel
  cost_move := by decide +kernel

/-- Some 4x4x4 position cannot be solved in fewer than 32 moves (single-slice turns: any one layer). -/
theorem gods_number_sstm : ∃ s, Reachable s ∧ ∀ sol : List Block, (∀ b ∈ sol, b.lo = b.hi) →
    Solved (applyAll sol s) → 32 ≤ sol.length := by
  obtain ⟨s, h1, h2⟩ := lower_bound sstm 31 (by decide +kernel)
  exact ⟨s, h1, fun sol ok hs => h2 sol (fun b hb => decide_eq_true (ok b hb)) hs⟩

/-- Some 4x4x4 position cannot be solved in fewer than 35 moves (outer-block turns: any block containing an outer layer (R, Rw, 3Rw, ...)). -/
theorem gods_number_obtm : ∃ s, Reachable s ∧ ∀ sol : List Block, (∀ b ∈ sol, b.lo ≤ b.hi ∧ (b.lo = 0 ∨ b.hi = 3)) →
    Solved (applyAll sol s) → 35 ≤ sol.length := by
  obtain ⟨s, h1, h2⟩ := lower_bound obtm 34 (by decide +kernel)
  exact ⟨s, h1, fun sol ok hs => h2 sol (fun b hb => decide_eq_true (ok b hb)) hs⟩

/-- Some 4x4x4 position cannot be solved in fewer than 29 moves (block turns: any contiguous block of layers). -/
theorem gods_number_btm : ∃ s, Reachable s ∧ ∀ sol : List Block, (∀ b ∈ sol, b.lo ≤ b.hi) →
    Solved (applyAll sol s) → 29 ≤ sol.length := by
  obtain ⟨s, h1, h2⟩ := lower_bound btm 28 (by decide +kernel)
  exact ⟨s, h1, fun sol ok hs => h2 sol (fun b hb => decide_eq_true (ok b hb)) hs⟩

end Cube4

#print axioms Cube4.gods_number_sstm
#print axioms Cube4.gods_number_obtm
#print axioms Cube4.gods_number_btm
