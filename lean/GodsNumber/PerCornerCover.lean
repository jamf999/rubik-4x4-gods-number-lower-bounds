import GodsNumber.Main
import GodsNumber.Corner
import GodsNumber.PerCorner
import GodsNumber.CornerCount

/-! # BTM ≥ 30 and SSTM ≥ 33 by counting one corner state at a time

* `cover_corner`, `ball_cover_corner`: the canonical words with a given corner state `σ` number at most
  `cntCornerBound M n a σ` and `perCornerBallBound M d σ`, the recurrence that tracks the corner state.
* `lower_bound_perCorner`: if that bound is below the number `(24!)^2 / 24^6` of positions with corner state `σ`,
  some position needs more than `d` moves. The constant matters. With `(24!/2)^2` as in `lower_bound_corner` the
  hypothesis fails for every `σ` at BTM 29 and SSTM 32 (the smallest ratios are 1.66 and 2.39, against
  0.41 and 0.60 for the sharp constant), so section 1 proves the sharp count.
* The recurrence is evaluated for 48 corner states at once, on a quotient with 76545 classes instead of the
  3674160 states of `cornerBallArr` (`sum_ball`, `classBall_eq`).

Everything is proved in the kernel except the two inequalities `btm_count` and `sstm_count`, which use
`native_decide` and so trust the Lean compiler (see `#print axioms` at the end). -/
namespace Cube4
open Equiv

/-! ## 1. The sharp number of positions per corner state

`many_positions_corner` only uses even wing and even centre permutations, which loses a factor 4.
One turn of layer 1 is odd on the wings and fixes the corners, and exchanging two centres of one colour is
invisible. So all `(24!)^2 / 24^6` positions occur. -/

/-- the turn of the inner layer 1 about axis 0: trivial on corners, odd on wings -/
def inner : Gam := ft 0 (1, 0, 0)

theorem inner_table : (∀ i : Fin 24, ft 0 (1, 0, 0) 0 i = i) ∧
    (∀ i : Fin 24, ft 0 (1, 0, 0) 2 i = ft 0 (1, 0, 0) 1 i) := by decide +kernel
theorem inner_sign : Perm.sign (inner 1) = -1 := by decide +kernel
theorem inner_mem : inner ∈ G := Subgroup.subset_closure ⟨_, _, rfl⟩
theorem centre_swap : ∃ a b : Fin 24, a ≠ b ∧ ∀ i, face 3 (swap a b i) = face 3 i := by decide +kernel

/-- every wing permutation together with every centre colouring is reachable without moving the corners -/
theorem all_wings_centres (w x : Perm (Fin 24)) :
    ∃ g ∈ G, g 0 = 1 ∧ act g start = act (wg w * cn x) start := by
  obtain ⟨y, hy, y0, y2, w', hw', e⟩ : ∃ y ∈ G, y 0 = 1 ∧ y 2 = y 1 ∧
      ∃ w' ∈ alternatingGroup (Fin 24), y 1 * w' = w := by
    rcases Int.units_eq_one_or (Perm.sign w) with h | h
    · exact ⟨1, G.one_mem, rfl, rfl, w, Perm.mem_alternatingGroup.2 h, by simp⟩
    · refine ⟨inner, inner_mem, Equiv.ext inner_table.1, Equiv.ext inner_table.2, (inner 1)⁻¹ * w, ?_,
        by simp⟩
      rw [Perm.mem_alternatingGroup, map_mul, Perm.sign_inv, inner_sign, h]; rfl
  obtain ⟨x', hx', ex⟩ : ∃ x' ∈ alternatingGroup (Fin 24),
      ∀ i, face 3 ((y 3 * x')⁻¹ i) = face 3 (x⁻¹ i) := by
    rcases Int.units_eq_one_or (Perm.sign ((y 3)⁻¹ * x)) with h | h
    · exact ⟨_, Perm.mem_alternatingGroup.2 h, fun i => by simp⟩
    · obtain ⟨a, b, hab, hs⟩ := centre_swap
      refine ⟨(y 3)⁻¹ * x * swap a b, ?_, fun i => ?_⟩
      · rw [Perm.mem_alternatingGroup, map_mul, h, Perm.sign_swap hab]; rfl
      · rw [mul_assoc, mul_inv_cancel_left, mul_inv_rev, swap_inv, Perm.mul_apply, hs]
  refine ⟨y * wg w' * cn x', G.mul_mem (G.mul_mem hy (wg_mem _ hw')) (cn_mem _ hx'), ?_, ?_⟩
  · simp [wg, cn, y0]
  · funext c i
    fin_cases c
    · simp [act, wg, cn, y0]
    · simp [act, wg, cn, ← e]
    · simp [act, wg, cn, ← e, y2]
    · simpa [act, start, wg, cn] using ex i

open Classical in
/-- `many_positions_corner` with the sharp constant -/
theorem many_positions_corner_sharp {t : Gam} (ht : t ∈ G) :
    ∃ P : Finset State, (∀ s ∈ P, ∃ g ∈ G, (∀ i, g 0 i = t 0 i) ∧ s = act g start) ∧
      (24).factorial ^ 2 ≤ 24 ^ 6 * P.card := by
  let F : Perm (Fin 24) × Perm (Fin 24) → State := fun p => act (t * (wg p.1 * cn p.2)) start
  -- opaque, so that nothing tries to enumerate it
  obtain ⟨U, hU⟩ : ∃ U : Finset (Perm (Fin 24) × Perm (Fin 24)), U = Finset.univ := ⟨_, rfl⟩
  refine ⟨U.image F, ?_, ?_⟩
  · intro s hs
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hs
    obtain ⟨g, hg, g0, e⟩ := all_wings_centres p.1 p.2
    exact ⟨t * g, G.mul_mem ht hg, fun i => by simp [g0], by simp only [F]; rw [act_mul t, act_mul t, e]⟩
  · have hc : U.card = (24).factorial ^ 2 := by
      rw [hU, Finset.card_univ, Fintype.card_prod, Fintype.card_perm, Fintype.card_fin, sq]
    rw [← hc]
    refine Finset.card_le_mul_card_image _ _ fun s hs => ?_
    obtain ⟨⟨w0, x0⟩, -, rfl⟩ := Finset.mem_image.1 hs
    refine le_trans ?_ (fibre x0)
    have key : ∀ p ∈ U.filter (fun p => F p = F (w0, x0)),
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

/-- `lower_bound_corner` with the sharp constant `(24!)^2` in place of `(24!/2)^2` -/
theorem lower_bound_corner_sharp (M : Metric) (d : ℕ) (S : Finset Gam) (t : Gam) (ht : t ∈ G)
    (hS : ∀ g, Ball M d g → (∀ i, g 0 i = t 0 i) → g ∈ S)
    (hd : 24 ^ 6 * S.card < (24).factorial ^ 2) :
    ∃ s, Reachable s ∧ ∀ sol : List Block, (∀ b ∈ sol, M.ok b.lo b.hi = true) →
      Solved (applyAll sol s) → d < sol.length := by
  classical
  by_contra hc
  push Not at hc
  obtain ⟨P, p1, p2⟩ := many_positions_corner_sharp ht
  have sub : P ⊆ S.image fun g => act g start := by
    intro s hs
    obtain ⟨g, hg, hgt, rfl⟩ := p1 s hs
    obtain ⟨sol, ok, hsol, len⟩ := hc _ (reachable_of_G hg)
    obtain ⟨g', hb, e⟩ := ball_of_solvable M hg ok hsol len
    refine Finset.mem_image.2 ⟨g', hS _ hb fun i => ?_, e⟩
    rw [← hgt i]
    exact corner_eq (hb.mem_G M) hg (fun i => congrFun (congrFun e 0) i) i
  have h1 := (Finset.card_le_card sub).trans Finset.card_image_le
  have h2 := Nat.mul_le_mul_left (24 ^ 6) h1
  omega

/-! ## 2. The per-corner recurrence

It is stated for any set `X` of states on which the three quarter turns of the outer layer act, because it is
used twice: with `X = Perm (Fin 24)` (the corner state itself) and with a small quotient that can be computed.
A last syllable with corner action `q` and cost `c` comes from the state `-q` quarter turns away. -/
section recurrence
variable {X : Type*} (M : Metric)

/-- words ending on an axis with quarter turn `t`; `b1 b2 b3` count the prefixes of cost 1, 2, 3 less -/
def lastSyll (t : X → X) (b1 b2 b3 : X → ℕ) (x : X) : ℕ :=
  ∑ q : Fin 4, (cornerNum M q 1 * b1 (t^[(-q).val] x) + cornerNum M q 2 * b2 (t^[(-q).val] x) +
    cornerNum M q 3 * b3 (t^[(-q).val] x))

/-- `prefixCount (n + 2) a x`: words of cost `n` in state `x` that are empty or end on an axis other than `a`.
The shift by 2 provides the two zero layers the recurrence starts from. -/
def prefixCount (T : Fin 3 → X → X) (δ : X → ℕ) : ℕ → Fin 3 → X → ℕ
  | 0 => fun _ _ => 0
  | 1 => fun _ _ => 0
  | 2 => fun _ => δ
  | n + 3 => fun a x => ∑ b ∈ Finset.univ.filter (· ≠ a),
      lastSyll M (T b) (prefixCount T δ (n + 2) b) (prefixCount T δ (n + 1) b) (prefixCount T δ n b) x

/-- words of cost `n` with last axis `a` in state `x` -/
def wordCount (T : Fin 3 → X → X) (δ : X → ℕ) : ℕ → Fin 3 → X → ℕ
  | 0 => fun _ _ => 0
  | n + 1 => fun a =>
      lastSyll M (T a) (prefixCount M T δ (n + 2) a) (prefixCount M T δ (n + 1) a) (prefixCount M T δ n a)

/-- words of cost at most `d` in state `x`, the empty one included -/
def ballCount (T : Fin 3 → X → X) (δ : X → ℕ) (d : ℕ) (x : X) : ℕ :=
  δ x + ∑ n ∈ Finset.range (d + 1), ∑ a : Fin 3, wordCount M T δ n a x

theorem prefixCount_succ (T : Fin 3 → X → X) (δ : X → ℕ) (n a x) :
    prefixCount M T δ (n + 3) a x = ∑ b ∈ Finset.univ.filter (· ≠ a), wordCount M T δ (n + 1) b x := rfl

end recurrence

/-! ## 3. The per-corner cover -/

/-- a quarter turn of the outer layer, on corner states -/
def cornerStep (a : Fin 3) (σ : Perm (Fin 24)) : Perm (Fin 24) := σ * ft a (0, 0, 1) 0
/-- the empty word has corner state 1 -/
def cornerOne (σ : Perm (Fin 24)) : ℕ := if σ = 1 then 1 else 0

/-- bound for canonical words of cost `n` with last axis `a` and corner state `σ` -/
def cntCornerBound (M : Metric) (n : ℕ) (a : Fin 3) (σ : Perm (Fin 24)) : ℕ :=
  wordCount M cornerStep cornerOne n a σ
/-- bound for the elements of the ball of radius `d` with corner state `σ` -/
def perCornerBallBound (M : Metric) (d : ℕ) (σ : Perm (Fin 24)) : ℕ :=
  ballCount M cornerStep cornerOne d σ

theorem cornerStep_iter (a : Fin 3) (q : Fin 4) (σ : Perm (Fin 24)) :
    (cornerStep a)^[q.val] σ = σ * ft a (0, 0, q) 0 := by
  have h : ∀ n : ℕ, (cornerStep a)^[n] σ = σ * (ft a (0, 0, 1) 0) ^ n := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply', ih, cornerStep, pow_succ, mul_assoc]
  have h2 : ft a (0, 0, 2) = ft a (0, 0, 1) * ft a (0, 0, 1) := by rw [← ft_add]; rfl
  have h3 : ft a (0, 0, 3) = ft a (0, 0, 1) * (ft a (0, 0, 1) * ft a (0, 0, 1)) := by
    rw [← ft_add, ← ft_add]; rfl
  have h0 : ft a (0, 0, 0) = 1 := ft_zero a
  rw [h]
  fin_cases q
  · show σ * _ ^ 0 = σ * ft a (0, 0, 0) 0; rw [h0]; rfl
  · show σ * _ ^ 1 = σ * ft a (0, 0, 1) 0; rw [pow_one]
  · show σ * _ ^ 2 = σ * ft a (0, 0, 2) 0; rw [h2, pow_two]; rfl
  · show σ * _ ^ 3 = σ * ft a (0, 0, 3) 0; rw [h3, pow_succ', pow_two]; rfl

/-- the corner state before the last syllable -/
theorem corner_prefix (h : Gam) (a : Fin 3) (w : Fr) :
    h 0 = (cornerStep a)^[(-w.2.2).val] ((h * ft a w) 0) := by
  rw [cornerStep_iter]
  have e : ft a w 0 * ft a (0, 0, -w.2.2) 0 = 1 := by
    have e1 : ft a w 0 = ft a (0, 0, w.2.2) 0 := Equiv.ext fun i => ft_corner a w i
    rw [e1, ← Pi.mul_apply, ← ft_add]
    have : ((0, 0, w.2.2) + (0, 0, -w.2.2) : Fr) = 0 := by ext <;> simp
    rw [this, ft_zero]; rfl
  rw [Pi.mul_apply, mul_assoc, e, mul_one]

/-- the words counted by `prefixCount m a` -/
def IsPrefix (M : Metric) (m : ℕ) (a : Fin 3) (g : Gam) : Prop :=
  (m = 2 ∧ g = 1) ∨ ∃ b ≠ a, ∃ n, m = n + 2 ∧ Can M n b g

theorem Can.split {M : Metric} {n a g} (h : Can M n a g) :
    ∃ k p w, w ≠ 0 ∧ n = k + M.cost w ∧ IsPrefix M (k + 2) a p ∧ g = p * ft a w := by
  cases h with
  | first _ w hw => exact ⟨0, 1, w, hw, by simp, Or.inl ⟨rfl, rfl⟩, by simp⟩
  | step k b g _ w hg hb hw => exact ⟨k, g, w, hw, rfl, Or.inr ⟨b, hb, k, rfl, hg⟩, rfl⟩

open Classical in
/-- one step of the cover -/
theorem cover_lastSyll (M : Metric) (n : ℕ) (a : Fin 3) (σ : Perm (Fin 24))
    (ih : ∀ m < n + 3, ∀ τ : Perm (Fin 24), ∃ S : Finset Gam,
      S.card ≤ prefixCount M cornerStep cornerOne m a τ ∧ ∀ g, IsPrefix M m a g → g 0 = τ → g ∈ S) :
    ∃ S : Finset Gam, S.card ≤ cntCornerBound M (n + 1) a σ ∧ ∀ g, Can M (n + 1) a g → g 0 = σ → g ∈ S := by
  choose S h1 h2 using ih
  let τ : Fin 4 → Perm (Fin 24) := fun q => (cornerStep a)^[(-q).val] σ
  let W : Fin 4 → ℕ → Finset Fr := fun q c => Finset.univ.filter fun w : Fr => w ≠ 0 ∧ w.2.2 = q ∧ M.cost w = c
  let E : Fin 4 → ℕ → Finset Gam → Finset Gam := fun q c B => (W q c ×ˢ B).image fun p => p.2 * ft a p.1
  have hE : ∀ q c B, (E q c B).card ≤ cornerNum M q c * B.card := fun q c B =>
    Finset.card_image_le.trans (Finset.card_product _ _).le
  refine ⟨Finset.univ.biUnion fun q => E q 1 (S (n + 2) (by omega) (τ q)) ∪
    E q 2 (S (n + 1) (by omega) (τ q)) ∪ E q 3 (S n (by omega) (τ q)), ?_, ?_⟩
  · unfold cntCornerBound wordCount lastSyll
    refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun q _ => ?_)
    refine (Finset.card_union_le _ _).trans (Nat.add_le_add ((Finset.card_union_le _ _).trans
      (Nat.add_le_add ?_ ?_)) ?_)
    · exact (hE _ _ _).trans (Nat.mul_le_mul_left _ (h1 _ _ _))
    · exact (hE _ _ _).trans (Nat.mul_le_mul_left _ (h1 _ _ _))
    · exact (hE _ _ _).trans (Nat.mul_le_mul_left _ (h1 _ _ _))
  · intro g hg hσ
    obtain ⟨k, p, w, hw, hk, hp, rfl⟩ := hg.split
    have h0 : M.cost w ≠ 0 := fun h => hw ((M.cost_zero w).1 h)
    have h3 := M.cost_le w
    have hτ : p 0 = τ w.2.2 := by
      have := corner_prefix p a w
      rwa [hσ] at this
    have mk : ∀ c B, M.cost w = c → p ∈ B → p * ft a w ∈ E w.2.2 c B := fun c B hc hB =>
      Finset.mem_image.2 ⟨(w, p), Finset.mem_product.2 ⟨by simp [W, hw, hc], hB⟩, rfl⟩
    refine Finset.mem_biUnion.2 ⟨w.2.2, Finset.mem_univ _, ?_⟩
    rcases (by omega : M.cost w = 1 ∨ M.cost w = 2 ∨ M.cost w = 3) with h | h | h
    · refine Finset.mem_union_left _ (Finset.mem_union_left _ (mk _ _ h (h2 _ _ _ _ ?_ hτ)))
      rwa [show n + 2 = k + 2 by omega]
    · refine Finset.mem_union_left _ (Finset.mem_union_right _ (mk _ _ h (h2 _ _ _ _ ?_ hτ)))
      rwa [show n + 1 = k + 2 by omega]
    · refine Finset.mem_union_right _ (mk _ _ h (h2 _ _ _ _ ?_ hτ))
      rwa [show n = k + 2 by omega]

open Classical in
theorem cover_prefix (M : Metric) (m : ℕ) : ∀ (a : Fin 3) (σ : Perm (Fin 24)), ∃ S : Finset Gam,
    S.card ≤ prefixCount M cornerStep cornerOne m a σ ∧ ∀ g, IsPrefix M m a g → g 0 = σ → g ∈ S := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro a σ
  match m, ih with
  | 0, _ => exact ⟨∅, by simp, by rintro g (⟨h, -⟩ | ⟨b, -, n, h, -⟩) <;> omega⟩
  | 1, _ => exact ⟨∅, by simp, by rintro g (⟨h, -⟩ | ⟨b, -, n, h, -⟩) <;> omega⟩
  | 2, _ =>
    refine ⟨if σ = 1 then {1} else ∅, ?_, ?_⟩
    · simp only [prefixCount, cornerOne]; split_ifs <;> simp
    · rintro g (⟨-, rfl⟩ | ⟨b, -, n, h, hc⟩) hσ
      · rw [ite_eq_left (show σ = 1 from hσ.symm)]; simp
      · have := hc.pos M; omega
  | n + 3, ih =>
    choose S h1 h2 using fun b => cover_lastSyll M n b σ fun m hm τ => ih m hm b τ
    refine ⟨(Finset.univ.filter (· ≠ a)).biUnion S, ?_, ?_⟩
    · rw [prefixCount_succ]
      exact Finset.card_biUnion_le.trans (Finset.sum_le_sum fun b _ => h1 b)
    · rintro g (⟨h, -⟩ | ⟨b, hb, k, h, hc⟩) hσ
      · omega
      · obtain rfl : k = n + 1 := by omega
        exact Finset.mem_biUnion.2 ⟨b, by simp [hb], h2 b g hc hσ⟩

/-- **Per-corner cover theorem** -/
theorem cover_corner (M : Metric) (n : ℕ) (a : Fin 3) (σ : Perm (Fin 24)) :
    ∃ S : Finset Gam, S.card ≤ cntCornerBound M n a σ ∧
      ∀ g, Can M n a g → (∀ i, g 0 i = σ i) → g ∈ S := by
  cases n with
  | zero => exact ⟨∅, by simp, fun g hg => absurd (hg.pos M) (lt_irrefl 0)⟩
  | succ n =>
    obtain ⟨S, h1, h2⟩ := cover_lastSyll M n a σ fun m _ τ => cover_prefix M m a τ
    exact ⟨S, h1, fun g hg hσ => h2 g hg (Equiv.ext hσ)⟩

open Classical in
/-- **Per-corner ball cover** -/
theorem ball_cover_corner (M : Metric) (d : ℕ) (σ : Perm (Fin 24)) :
    ∃ S : Finset Gam, S.card ≤ perCornerBallBound M d σ ∧
      ∀ g, Ball M d g → (∀ i, g 0 i = σ i) → g ∈ S := by
  choose S h1 h2 using fun n a => cover_corner M n a σ
  refine ⟨(if σ = 1 then {1} else ∅) ∪ (Finset.range (d + 1)).biUnion fun n => Finset.univ.biUnion (S n),
    ?_, ?_⟩
  · refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
    · simp only [cornerOne]; split_ifs <;> simp
    · exact Finset.card_biUnion_le.trans (Finset.sum_le_sum fun n _ =>
        Finset.card_biUnion_le.trans (Finset.sum_le_sum fun a _ => h1 n a))
  · rintro g (rfl | ⟨n, hn, a, h⟩) hσ
    · refine Finset.mem_union_left _ ?_
      rw [ite_eq_left (show σ = 1 from Equiv.ext fun i => (hσ i).symm)]; simp
    · refine Finset.mem_union_right _ ?_
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_univ, true_and]
      exact ⟨n, by omega, a, h2 n a g h hσ⟩

/-! ## 4. Summing the recurrence over a class of corner states

Turns act on corner states from the right, so a quotient of the states that the turns respect satisfies the
same recurrence, and its count is the total over the class. -/
section classes
variable {X : Type*} (M : Metric) (T : Fin 3 → X → X) (δ : X → ℕ) (Rep : X → Perm (Fin 24) → Prop)

theorem cornerStep_iter_injective (a : Fin 3) (k : ℕ) : Function.Injective (cornerStep a)^[k] :=
  Function.Injective.iterate (fun _ _ h => mul_right_cancel h) k

theorem Rep_iter {T : Fin 3 → X → X} {Rep : X → Perm (Fin 24) → Prop}
    (hT : ∀ a x σ, Rep x σ → Rep (T a x) (cornerStep a σ)) (a k x σ) (h : Rep x σ) :
    Rep ((T a)^[k] x) ((cornerStep a)^[k] σ) := by
  induction k with
  | zero => exact h
  | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply']; exact hT _ _ _ ih

/-- `c` summed over any set of states in class `x` is at most `b x` -/
def SumLe (Rep : X → Perm (Fin 24) → Prop) (c : Perm (Fin 24) → ℕ) (b : X → ℕ) : Prop :=
  ∀ (x : X) (A : Finset (Perm (Fin 24))), (∀ σ ∈ A, Rep x σ) → ∑ σ ∈ A, c σ ≤ b x

variable {M T δ Rep} (hT : ∀ a x σ, Rep x σ → Rep (T a x) (cornerStep a σ)) (h1 : ∀ x, Rep x 1 → 1 ≤ δ x)
include hT

open Classical in
theorem sum_shift (a : Fin 3) (k : ℕ) {c b} (h : SumLe Rep c b) :
    SumLe Rep (fun σ => c ((cornerStep a)^[k] σ)) (fun x => b ((T a)^[k] x)) := fun x A hA => by
  rw [← Finset.sum_image (f := c) (g := (cornerStep a)^[k])
    fun _ _ _ _ e => cornerStep_iter_injective a k e]
  refine h _ _ fun τ hτ => ?_
  obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.1 hτ
  exact Rep_iter hT a k x σ (hA σ hσ)

theorem sum_lastSyll (a : Fin 3) {c1 c2 c3 b1 b2 b3} (k1 : SumLe Rep c1 b1) (k2 : SumLe Rep c2 b2)
    (k3 : SumLe Rep c3 b3) :
    SumLe Rep (lastSyll M (cornerStep a) c1 c2 c3) (lastSyll M (T a) b1 b2 b3) := fun x A hA => by
  unfold lastSyll
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun q _ => ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
  exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ (sum_shift hT a _ k1 x A hA))
    (Nat.mul_le_mul_left _ (sum_shift hT a _ k2 x A hA))) (Nat.mul_le_mul_left _ (sum_shift hT a _ k3 x A hA))

include h1

omit hT in
theorem sum_one : SumLe Rep cornerOne δ := fun x A hA => by
  classical
  unfold cornerOne
  rw [Finset.sum_ite_eq' A 1 fun _ => 1]
  split_ifs with h
  · exact h1 x (hA 1 h)
  · exact Nat.zero_le _

theorem sum_prefix (m : ℕ) : ∀ a : Fin 3,
    SumLe Rep (prefixCount M cornerStep cornerOne m a) (prefixCount M T δ m a) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro a
  match m, ih with
  | 0, _ => intro x A _; simp [prefixCount]
  | 1, _ => intro x A _; simp [prefixCount]
  | 2, _ => exact sum_one h1
  | n + 3, ih =>
    intro x A hA
    simp only [prefixCount]
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun b _ => sum_lastSyll hT b (ih _ (by omega) b) (ih _ (by omega) b)
      (ih _ (by omega) b) x A hA

theorem sum_ball (d : ℕ) : SumLe Rep (perCornerBallBound M d) (ballCount M T δ d) := fun x A hA => by
  unfold perCornerBallBound ballCount
  rw [Finset.sum_add_distrib, Finset.sum_comm]
  refine Nat.add_le_add (sum_one h1 x A hA) (Finset.sum_le_sum fun n _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun a _ => ?_
  cases n with
  | zero => simp [wordCount]
  | succ n => exact sum_lastSyll hT a (sum_prefix hT h1 _ a) (sum_prefix hT h1 _ a) (sum_prefix hT h1 _ a) x A hA

end classes

/-! ## 5. The quotient that is computed

The seven places for the moving corners get colours `0 0 0 0 1 2 2`. A class remembers the colour of the place of
each cubie and all twists: `105 * 729` classes instead of `5040 * 729` states, each holding `4! * 2! = 48` states. -/

/-- number of classes -/
def NQ : ℕ := 76545
/-- colour of a place; place 7 is DBL -/
def placeColour (p : ℕ) : ℕ := [0, 0, 0, 0, 1, 2, 2, 3].getD p 0
/-- colour of the place and twist of a corner sticker -/
def stickerLab (i : ℕ) : ℕ := 3 * placeColour (cornerCubie i) + cornerTwist i
/-- the 105 colour patterns in lexicographic order, 2 bits per colour -/
def patternTab : ℕ := 0x1a012810a102900a009808608188068018062048842240880920848812804818212090820908842810860248089028409802900802902242092026009028422120860210a048818204a01880680101a012810a102802602182062018062048842202482122048182120824221086022408029022420920240a108848210a04881280406804a0428026021820601881220248212060824200a408908240a1088428101a01280260218062024802902240a101a009802900
def pattern (k : ℕ) : List ℕ := (List.range 7).map fun j => (patternTab >>> (14 * k + 2 * j)) % 4
/-- quarter turns on pattern numbers, 7 bits per entry -/
def patternTurnTab (a : Fin 3) : ℕ := match a with
  | 0 => 0x496ecd931ceed82f5da3365c92a4478ce9cb86cd5a2d58ad52951893a344871e1c17d3254880f9eb55aad48b0603f3a70d91203c58a1220386bd4e9513464c05080eedcb766c57a13e74d992e24384f9ebc2e58a94264870d1808080
  | 1 => 0x59a7430cf8905f487a68ba62c447361a2d18a0ac022004b40ac3f76b4ecd34e9574504b310ac02abd731dbb563457ab8aa52cf4704ccb2f25f8b0e5428125fc77918e273665d984a4dc9270908371ed4634441d90662857835ca4f28
  | 2 => 0x387729cba489f1a54c62112286ed932d14e1dbc64d5cbb0e2152ed1be86ad87d71836d102362c8e5d1942a63914ac92c99e75ec32e68f215ad437cf1fc4891e0c281f8611441849735e3d0006a071532782ab5a041122e9530b3a83e
def patternTurn (a : Fin 3) (k : ℕ) : ℕ := (patternTurnTab a >>> (7 * k)) % 128
/-- quarter turns on twist codes -/
def codeTurn (a : Fin 3) (c : ℕ) : ℕ := (twistTab a >>> (10 * c)) % 1024

def classStep (a : Fin 3) (x : Fin NQ) : Fin NQ :=
  ⟨(patternTurn a (x.val / 729) * 729 + codeTurn a (x.val % 729)) % NQ, Nat.mod_lt _ (by decide)⟩
def classOne (x : Fin NQ) : ℕ := if x.val = 0 then 1 else 0

/-- reference sticker of cubie `j` -/
def refS (j : ℕ) : Fin 24 := Fin.ofNat 24 (cornerRef j)
/-- `σ` is a corner state in class `x` -/
def InClass (x : Fin NQ) (σ : Perm (Fin 24)) : Prop :=
  (∀ i, σ (tw i) = tw (σ i)) ∧
  ∀ j : Fin 7, stickerLab (σ (refS j)) = 3 * (pattern (x.val / 729)).getD j 0 + (twistDecode (x.val % 729)).getD j 0

theorem patternTurn_tab : ∀ a : Fin 3, ∀ k : Fin 105, patternTurn a k < 105 ∧
    pattern (patternTurn a k) = permTurn a (pattern k) := by decide +kernel
theorem codeTurn_tab : ∀ a : Fin 3, ∀ c : Fin 729, codeTurn a c < 729 ∧
    twistDecode (codeTurn a c) = twistTurn a (twistDecode c) := by decide +kernel
theorem permTurn_getD (a : Fin 3) (p : List ℕ) (j : Fin 7) :
    (permTurn a p).getD j 0 = p.getD ((turnPos a).getD j 0) 0 := by
  fin_cases a <;> fin_cases j <;> rfl
theorem twistTurn_getD (a : Fin 3) (o : List ℕ) (j : Fin 7) :
    (twistTurn a o).getD j 0 = (o.getD ((turnPos a).getD j 0) 0 + (turnAdd a).getD j 0) % 3 := by
  fin_cases a <;> fin_cases j <;> rfl
theorem patternTurn_ok (a : Fin 3) (k : Fin 105) : patternTurn a k < 105 ∧ ∀ j : Fin 7,
    (pattern (patternTurn a k)).getD j 0 = (pattern k).getD ((turnPos a).getD j 0) 0 :=
  ⟨(patternTurn_tab a k).1, fun j => by rw [(patternTurn_tab a k).2, permTurn_getD]⟩
theorem codeTurn_ok (a : Fin 3) (c : Fin 729) : codeTurn a c < 729 ∧ ∀ j : Fin 7,
    (twistDecode (codeTurn a c)).getD j 0 =
      ((twistDecode c).getD ((turnPos a).getD j 0) 0 + (turnAdd a).getD j 0) % 3 :=
  ⟨(codeTurn_tab a c).1, fun j => by rw [(codeTurn_tab a c).2, twistTurn_getD]⟩
theorem twist_lt : ∀ c : Fin 729, ∀ j : Fin 7, (twistDecode c).getD j 0 < 3 := by decide +kernel
theorem turn_ref : ∀ a : Fin 3, ∀ j : Fin 7, (turnPos a).getD j 0 < 7 ∧
    ft a (0, 0, 1) 0 (refS j) = tw^[(turnAdd a).getD j 0] (refS ((turnPos a).getD j 0)) := by decide +kernel
/-- labels from 9 on belong to the fixed corner -/
theorem lab_tw : ∀ i : Fin 24, stickerLab i < 9 →
    stickerLab (tw i) = 3 * (stickerLab i / 3) + (stickerLab i % 3 + 1) % 3 := by decide +kernel
theorem pattern_lt : ∀ k : Fin 105, ∀ j : Fin 7, (pattern k).getD j 0 < 3 := by decide +kernel
theorem pattern_one : ∀ k : Fin 105, (∀ j : Fin 7, (pattern k).getD j 0 = placeColour j) → k.val = 0 := by
  decide +kernel
theorem twist_one : ∀ c : Fin 729, (∀ j : Fin 7, (twistDecode c).getD j 0 = 0) → c.val = 0 := by decide +kernel
theorem lab_ref : ∀ j : Fin 7, stickerLab (refS j) = 3 * placeColour j := by decide +kernel

theorem lab_tw_iter (n : ℕ) (i : Fin 24) (h : stickerLab i < 9) :
    stickerLab (tw^[n] i) = 3 * (stickerLab i / 3) + (stickerLab i % 3 + n) % 3 := by
  induction n with
  | zero => simp; omega
  | succ n ih => rw [Function.iterate_succ_apply', lab_tw _ (by omega), ih]; omega

theorem InClass.step (a : Fin 3) (x : Fin NQ) (σ : Perm (Fin 24)) (h : InClass x σ) :
    InClass (classStep a x) (cornerStep a σ) := by
  obtain ⟨h1, h2⟩ := h
  have hx : x.val / 729 < 105 := by have := x.isLt; unfold NQ at this; omega
  have hy : x.val % 729 < 729 := Nat.mod_lt _ (by omega)
  obtain ⟨p1, p2⟩ := patternTurn_ok a ⟨_, hx⟩
  obtain ⟨c1, c2⟩ := codeTurn_ok a ⟨_, hy⟩
  simp only at p1 p2 c1 c2
  have v : (classStep a x).val = patternTurn a (x.val / 729) * 729 + codeTurn a (x.val % 729) :=
    Nat.mod_eq_of_lt (by unfold NQ; omega)
  have hi : ∀ (n : ℕ) i, σ (tw^[n] i) = tw^[n] (σ i) := fun n i => by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', h1, ih]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · simp only [cornerStep, Perm.mul_apply]; rw [ft_tw, h1]
  · obtain ⟨r1, r2⟩ := turn_ref a j
    rw [v, show (patternTurn a (x.val / 729) * 729 + codeTurn a (x.val % 729)) / 729 =
      patternTurn a (x.val / 729) by omega, show (patternTurn a (x.val / 729) * 729 +
      codeTurn a (x.val % 729)) % 729 = codeTurn a (x.val % 729) by omega, p2, c2]
    simp only [cornerStep, Perm.mul_apply]
    have h3 := h2 ⟨_, r1⟩
    have h4 := twist_lt ⟨_, hy⟩ ⟨_, r1⟩
    have h5 := pattern_lt ⟨_, hx⟩ ⟨_, r1⟩
    simp only at h3 h4 h5
    rw [r2, hi, lab_tw_iter _ _ (by omega)]
    omega

theorem InClass.one (x : Fin NQ) (h : InClass x 1) : 1 ≤ classOne x := by
  have hx : x.val / 729 < 105 := by have := x.isLt; unfold NQ at this; omega
  have hy : x.val % 729 < 729 := Nat.mod_lt _ (by omega)
  have h2 := fun j : Fin 7 => (lab_ref j).symm.trans (h.2 j)
  have h3 := fun j : Fin 7 => twist_lt ⟨_, hy⟩ j
  have k1 := pattern_one ⟨_, hx⟩ fun j => by have := h2 j; have := h3 j; simp only at *; omega
  have k2 := twist_one ⟨_, hy⟩ fun j => by have := h2 j; have := h3 j; simp only at *; omega
  simp only at k1 k2
  rw [classOne, ite_eq_left (by omega)]

/-! ## 6. The recurrence with arrays -/

/-- a function on classes as an array -/
def tab (f : Fin NQ → ℕ) : Array ℕ := Array.ofFn f
theorem tab_get (f : Fin NQ → ℕ) (x : Fin NQ) : (tab f).getD x.val 0 = f x := by
  simp [tab, Array.getD]

/-- the quarter turns -/
def classTurns : AxisArrays :=
  let mk := fun a : Fin 3 =>
    let p := Array.ofFn fun k : Fin 105 => patternTurn a k.val * 729
    let q := Array.ofFn fun c : Fin 729 => codeTurn a c.val
    tab fun x => (p.getD (x.val / 729) 0 + q.getD (x.val % 729) 0) % NQ
  ⟨mk 0, mk 1, mk 2⟩

theorem classTurns_get (a : Fin 3) (x : Fin NQ) : (classTurns.get a).getD x.val 0 = (classStep a x).val := by
  have hx : x.val / 729 < 105 := by have := x.isLt; unfold NQ at this; omega
  have hy : x.val % 729 < 729 := Nat.mod_lt _ (by omega)
  fin_cases a <;> simp only [classTurns, AxisArrays.get, tab_get, classStep] <;> simp [Array.getD, hx, hy]

/-- `CornerLayers.next` on classes -/
def classNext (N : Array ℕ) (T : AxisArrays) (L : CornerLayers) : CornerLayers :=
  let w := fun a : Fin 3 =>
    let t := T.get a
    let b1 := L.b1.get a
    let b2 := L.b2.get a
    let b3 := L.b3.get a
    tab fun x => cornerEntry N t b1 b2 b3 x.val
  let x := w 0
  let y := w 1
  let z := w 2
  let add := fun u v : Array ℕ => tab fun s => u.getD s.val 0 + v.getD s.val 0
  ⟨⟨add y z, add x z, add x y⟩, L.b1, L.b2,
    tab fun s => L.ball.getD s.val 0 + (x.getD s.val 0 + y.getD s.val 0 + z.getD s.val 0)⟩

def classLayers (N : Array ℕ) (T : AxisArrays) : ℕ → CornerLayers
  | 0 => let e := tab classOne; ⟨⟨e, e, e⟩, ⟨#[], #[], #[]⟩, ⟨#[], #[], #[]⟩, e⟩
  | n + 1 => classNext N T (classLayers N T n)

theorem cornerNumArr_get (M : Metric) : ∀ q c : Fin 4,
    (cornerNumArr M).getD (4 * q.val + c.val) 0 = cornerNum M q c.val := by
  intro q c
  have h : 4 * q.val + c.val < 16 := by omega
  have h1 : (4 * q.val + c.val) / 4 = q.val := by omega
  have h2 : (4 * q.val + c.val) % 4 = c.val := by omega
  simp [cornerNumArr, Array.getD, h, h1, h2]

theorem cornerEntry_eq (M : Metric) (a : Fin 3) (u1 u2 u3 : Array ℕ) (b1 b2 b3 : Fin NQ → ℕ)
    (h1 : ∀ x : Fin NQ, u1.getD x.val 0 = b1 x) (h2 : ∀ x : Fin NQ, u2.getD x.val 0 = b2 x)
    (h3 : ∀ x : Fin NQ, u3.getD x.val 0 = b3 x) (x : Fin NQ) :
    cornerEntry (cornerNumArr M) (classTurns.get a) u1 u2 u3 x.val = lastSyll M (classStep a) b1 b2 b3 x := by
  have n := fun q c : Fin 4 => cornerNumArr_get M q c
  have n01 := n 0 1; have n02 := n 0 2; have n03 := n 0 3
  have n11 := n 1 1; have n12 := n 1 2; have n13 := n 1 3
  have n21 := n 2 1; have n22 := n 2 2; have n23 := n 2 3
  have n31 := n 3 1; have n32 := n 3 2; have n33 := n 3 3
  clear n
  simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, show ((3 : Fin 4).val) = 3 from rfl]
    at n01 n02 n03 n11 n12 n13 n21 n22 n23 n31 n32 n33
  unfold cornerEntry lastSyll
  simp only [classTurns_get, h1, h2, h3, n01, n02, n03, n11, n12, n13, n21, n22, n23, n31, n32, n33,
    Fin.sum_univ_four]
  rfl

theorem filter_ne (f : Fin 3 → ℕ) : ∀ a : Fin 3, ∑ b ∈ Finset.univ.filter (· ≠ a), f b =
    match a with | 0 => f 1 + f 2 | 1 => f 0 + f 2 | 2 => f 0 + f 1 := by
  intro a
  fin_cases a <;> simp [Finset.sum_filter, Fin.sum_univ_three]

theorem classLayers_ok (M : Metric) (n : ℕ) :
    let L := classLayers (cornerNumArr M) classTurns n
    (∀ a, ∀ x : Fin NQ, (L.b1.get a).getD x.val 0 = prefixCount M classStep classOne (n + 2) a x) ∧
    (∀ a, ∀ x : Fin NQ, (L.b2.get a).getD x.val 0 = prefixCount M classStep classOne (n + 1) a x) ∧
    (∀ a, ∀ x : Fin NQ, (L.b3.get a).getD x.val 0 = prefixCount M classStep classOne n a x) ∧
    ∀ x : Fin NQ, L.ball.getD x.val 0 = ballCount M classStep classOne n x := by
  induction n with
  | zero =>
    refine ⟨fun a x => ?_, fun a x => ?_, fun a x => ?_, fun x => ?_⟩
    · fin_cases a <;> simp only [classLayers, AxisArrays.get, tab_get, prefixCount]
    · fin_cases a <;> simp [classLayers, AxisArrays.get, prefixCount]
    · fin_cases a <;> simp [classLayers, AxisArrays.get, prefixCount]
    · simp only [classLayers, tab_get]; simp [ballCount, wordCount]
  | succ n ih =>
    obtain ⟨i1, i2, i3, i4⟩ := ih
    have w : ∀ a, ∀ x : Fin NQ, cornerEntry (cornerNumArr M) (classTurns.get a)
        ((classLayers (cornerNumArr M) classTurns n).b1.get a)
        ((classLayers (cornerNumArr M) classTurns n).b2.get a)
        ((classLayers (cornerNumArr M) classTurns n).b3.get a) x.val =
        wordCount M classStep classOne (n + 1) a x :=
      fun a x => cornerEntry_eq M a _ _ _ _ _ _ (i1 a) (i2 a) (i3 a) x
    refine ⟨fun a x => ?_, i1, i2, fun x => ?_⟩
    · rw [prefixCount_succ, filter_ne]
      fin_cases a <;> simp only [classLayers, classNext, AxisArrays.get, tab_get, ← w]
    · simp only [classLayers, classNext, tab_get, w, i4]
      rw [ballCount, ballCount, Finset.sum_range_succ _ (n + 1), Fin.sum_univ_three]
      omega

/-- the number that is evaluated: words of cost at most `d` in class `x` -/
def classBall (M : Metric) (d x : ℕ) : ℕ := (classLayers (cornerNumArr M) classTurns d).ball.getD x 0

theorem classBall_eq (M : Metric) (d : ℕ) (x : Fin NQ) :
    classBall M d x.val = ballCount M classStep classOne d x := (classLayers_ok M d).2.2.2 x

/-! ## 7. The class with few words -/

/-- the class used in both metrics -/
def hardClass : Fin NQ := ⟨20300, by decide⟩
/-- words (in the letters of `GodsNumber.Lower`) for the 48 corner states in `hardClass` -/
def hardWords : List (List ℕ) :=
  [[112, 176, 80, 48, 160, 96, 144, 96, 144],
  [96, 32, 80, 16, 160, 16, 96, 48, 112, 32],
  [144, 80, 32, 176, 80, 16, 112, 48, 80, 48],
  [32, 80, 160, 80, 160, 48, 144, 80, 144, 80, 16],
  [112, 144, 16, 160, 48, 144, 96, 48, 160, 16],
  [16, 80, 176, 48, 80, 16, 112, 32, 160, 16],
  [160, 32, 80, 144, 32, 112, 16, 96, 160, 80, 16],
  [32, 176, 16, 80, 176, 16, 160, 32, 112, 16],
  [160, 16, 176, 80, 176, 112, 16, 176, 80, 32],
  [16, 176, 112, 48, 96, 176, 16, 160, 96, 16],
  [48, 112, 32, 160, 112, 16, 96, 144, 80, 16],
  [96, 48, 144, 48, 80, 16, 112, 144, 112, 32],
  [80, 176, 48, 80, 16, 112, 32, 160, 16],
  [160, 48, 176, 112, 16, 96, 16, 160, 96, 16],
  [16, 176, 16, 80, 176, 16, 160, 32, 112, 16],
  [112, 16, 96, 176, 48, 80, 48, 80, 32, 80, 16],
  [176, 112, 48, 96, 176, 16, 160, 96, 16],
  [144, 32, 160, 112, 144, 16, 176, 48, 144],
  [80, 160, 112, 16, 80, 176, 96, 48, 144, 32],
  [160, 32, 80, 32, 112, 16, 96, 144, 80, 16],
  [112, 48, 96, 144, 112, 48, 80, 16, 112, 16],
  [32, 80, 32, 112, 16, 112, 48, 144, 48, 96, 16],
  [144, 16, 80, 160, 96, 48, 144, 32, 176],
  [160, 32, 176, 48, 160, 48, 96, 16, 80, 32],
  [80, 32, 112, 16, 112, 48, 144, 48, 96, 16],
  [80, 32, 80, 32, 96, 176, 80, 48, 176, 80],
  [96, 176, 16, 176, 112, 176, 112, 32, 160, 16],
  [176, 96, 144, 112, 32, 160, 16, 80, 144],
  [176, 32, 144, 32, 112, 48, 160, 48, 176, 16],
  [32, 176, 112, 48, 96, 176, 16, 160, 96, 16],
  [112, 32, 160, 112, 16, 96, 144, 80, 16],
  [80, 48, 96, 160, 80, 176, 16, 80, 176],
  [32, 160, 48, 176, 112, 16, 96, 16, 160, 96, 16],
  [32, 80, 176, 48, 80, 16, 112, 32, 160, 16],
  [144, 48, 176, 96, 144, 112, 160, 16, 160, 48],
  [48, 176, 16, 80, 176, 16, 160, 32, 112, 16],
  [48, 176, 112, 48, 96, 176, 16, 160, 96, 16],
  [160, 16, 96, 176, 32, 144, 96, 160, 80, 32],
  [80, 48, 80, 176, 32, 176, 80, 32, 176, 16],
  [16, 112, 32, 160, 112, 16, 96, 144, 80, 16],
  [176, 16, 176, 16, 160, 16, 80, 16, 96, 16],
  [48, 160, 48, 176, 112, 16, 96, 16, 160, 96, 16],
  [176, 16, 80, 176, 16, 160, 32, 112, 16],
  [112, 160, 80, 176, 32, 80, 176, 48, 176, 16],
  [112, 48, 80, 144, 112, 48, 96, 16, 112, 16],
  [80, 32, 80, 32, 96, 176, 80, 48, 176],
  [80, 160, 80, 160, 48, 144, 80, 144, 80, 16],
  [144, 16, 80, 160, 96, 48, 144, 32, 176, 80]]

theorem hardWords_ok : ∀ ws ∈ hardWords, (∀ n ∈ ws, n < 192) ∧ ∀ j : Fin 7,
    stickerLab (evalN ws 0 (refS j)) = 3 * (pattern (hardClass.val / 729)).getD j 0 +
      (twistDecode (hardClass.val % 729)).getD j 0 := by decide +kernel
theorem hardWords_nodup :
    (hardWords.map fun ws => (List.range 24).map fun i => evalN ws 0 i).Nodup := by decide +kernel

theorem word_inClass {ws} (h : ws ∈ hardWords) : InClass hardClass (word ws 0) := by
  obtain ⟨h1, h2⟩ := hardWords_ok ws h
  exact ⟨fun i => G_tw (word_mem ws) i, fun j => by rw [word_apply ws h1]; exact h2 j⟩

theorem hardStates_nodup : (hardWords.map fun ws => word ws 0).Nodup := by
  refine List.Nodup.of_map (fun σ : Perm (Fin 24) => (List.range 24).map fun i => (σ (Fin.ofNat 24 i)).val) ?_
  rw [List.map_map]
  convert hardWords_nodup using 1
  refine List.map_congr_left fun ws h => List.map_congr_left fun i hi => ?_
  rw [word_apply ws (hardWords_ok ws h).1]
  congr 1
  exact Nat.mod_eq_of_lt (List.mem_range.1 hi)

open Classical in
/-- if the class total is small, one of its 48 corner states has few words -/
theorem few_words (M : Metric) (d : ℕ)
    (h : 24 ^ 6 * classBall M d hardClass.val < 48 * (24).factorial ^ 2) :
    ∃ σ : Perm (Fin 24), ∃ g ∈ G, (∀ i, g 0 i = σ i) ∧
      24 ^ 6 * perCornerBallBound M d σ < (24).factorial ^ 2 := by
  by_contra hc
  push Not at hc
  let A := (hardWords.map fun ws => word ws 0).toFinset
  have hA : A.card = 48 := by
    rw [List.toFinset_card_of_nodup hardStates_nodup, List.length_map]; rfl
  have mem : ∀ σ ∈ A, ∃ ws ∈ hardWords, word ws 0 = σ := fun σ hσ => by
    simpa [A] using hσ
  have h1 : ∑ σ ∈ A, perCornerBallBound M d σ ≤ classBall M d hardClass.val := by
    rw [classBall_eq]
    refine sum_ball InClass.step InClass.one d hardClass A fun σ hσ => ?_
    obtain ⟨ws, hw, rfl⟩ := mem σ hσ
    exact word_inClass hw
  have h2 : A.card • (24).factorial ^ 2 ≤ ∑ σ ∈ A, 24 ^ 6 * perCornerBallBound M d σ :=
    Finset.card_nsmul_le_sum _ _ _ fun σ hσ => by
      obtain ⟨ws, -, rfl⟩ := mem σ hσ
      exact hc _ _ (word_mem ws) fun _ => rfl
  rw [hA, smul_eq_mul, ← Finset.mul_sum] at h2
  exact absurd (h2.trans (Nat.mul_le_mul_left _ h1)) (not_le.2 h)

/-! ## 8. The lower bounds -/

/-- **Per-corner counting bound**, with the recurrence as the count -/
theorem lower_bound_perCorner (M : Metric) (d : ℕ)
    (hd : ∃ σ : Perm (Fin 24), ∃ g ∈ G, (∀ i, g 0 i = σ i) ∧
      24 ^ 6 * perCornerBallBound M d σ < (24).factorial ^ 2) :
    ∃ s, Reachable s ∧ ∀ sol : List Block, (∀ b ∈ sol, M.ok b.lo b.hi = true) →
      Solved (applyAll sol s) → d < sol.length := by
  obtain ⟨σ, g, hg, hσ, h⟩ := hd
  obtain ⟨S, c1, c2⟩ := ball_cover_corner M d σ
  exact lower_bound_corner_sharp M d S g hg (fun x hx e => c2 x hx fun i => (e i).trans (hσ i))
    ((Nat.mul_le_mul_left _ c1).trans_lt h)

/-- ratio 0.7606 -/
theorem btm_count : 24 ^ 6 * classBall btm 29 hardClass.val < 48 * (24).factorial ^ 2 := by native_decide
/-- ratio 0.9900 -/
theorem sstm_count : 24 ^ 6 * classBall sstm 32 hardClass.val < 48 * (24).factorial ^ 2 := by native_decide

/-- Some 4x4x4 position cannot be solved in fewer than 30 moves (block turns: any contiguous block of layers). -/
theorem gods_number_btm_30 : ∃ s, Reachable s ∧ ∀ sol : List Block, (∀ b ∈ sol, b.lo ≤ b.hi) →
    Solved (applyAll sol s) → 30 ≤ sol.length := by
  obtain ⟨s, h1, h2⟩ := lower_bound_perCorner btm 29 (few_words btm 29 btm_count)
  exact ⟨s, h1, fun sol ok hs => h2 sol (fun b hb => decide_eq_true (ok b hb)) hs⟩

/-- Some 4x4x4 position cannot be solved in fewer than 33 moves (single-slice turns: any one layer). -/
theorem gods_number_sstm_33 : ∃ s, Reachable s ∧ ∀ sol : List Block, (∀ b ∈ sol, b.lo = b.hi) →
    Solved (applyAll sol s) → 33 ≤ sol.length := by
  obtain ⟨s, h1, h2⟩ := lower_bound_perCorner sstm 32 (few_words sstm 32 sstm_count)
  exact ⟨s, h1, fun sol ok hs => h2 sol (fun b hb => decide_eq_true (ok b hb)) hs⟩

end Cube4

#print axioms Cube4.ball_cover_corner
#print axioms Cube4.lower_bound_perCorner
#print axioms Cube4.few_words
#print axioms Cube4.gods_number_btm_30
#print axioms Cube4.gods_number_sstm_33
