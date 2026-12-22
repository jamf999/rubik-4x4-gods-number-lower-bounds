import GodsNumber.Model

/-! # Counting what `d` moves can reach

Any product of `d` block moves equals a canonical word (non-trivial axis turns fixing the DBL corner,
consecutive axes different, total cost at most `d`) followed by a rotation of the whole cube. -/
namespace Cube4
open Equiv

/-- axis turns that leave layer 0 alone: the turns fixing the corner in layers (0,0,0) -/
abbrev Fr := Fin 4 × Fin 4 × Fin 4
def toV (w : Fr) : Fin 4 → Fin 4 := ![0, w.1, w.2.1, w.2.2]
def ft (a : Fin 3) (w : Fr) : Gam := turn a (toV w)
def whole (a : Fin 3) (k : Fin 4) : Gam := turn a fun _ => k
def reduce (v : Fin 4 → Fin 4) : Fr := (v 1 - v 0, v 2 - v 0, v 3 - v 0)

theorem toV_add (u w : Fr) : toV (u + w) = toV u + toV w := by
  funext l; fin_cases l <;> simp [toV]
theorem toV_zero : toV 0 = 0 := by funext l; fin_cases l <;> rfl
theorem ft_add (a u w) : ft a (u + w) = ft a u * ft a w := by simp [ft, toV_add, turn_add]
theorem ft_zero (a) : ft a 0 = 1 := by simp [ft, toV_zero, turn_zero]
theorem turn_reduce (a v) : turn a v = ft a (reduce v) * whole a (v 0) := by
  unfold ft whole; rw [← turn_add]; congr 1; funext l; fin_cases l <;> simp [toV, reduce]

/-! ## Rotations of the whole cube -/
inductive Rot : Gam → Prop
  | one : Rot 1
  | step (b ρ) : Rot ρ → Rot (whole b 1 * ρ)

theorem whole_succ (a) (k : Fin 4) : whole a (1 + k) = whole a 1 * whole a k := by
  unfold whole; rw [← turn_add]; rfl
theorem Rot.whole_mul (a k) {ρ} (h : Rot ρ) : Rot (whole a k * ρ) := by
  have h0 : Rot (whole a 0 * ρ) := by
    have : whole a 0 = 1 := turn_zero a
    rwa [this, one_mul]
  have st : ∀ k, Rot (whole a k * ρ) → Rot (whole a (1 + k) * ρ) := fun k hk => by
    rw [whole_succ, mul_assoc]; exact Rot.step _ _ hk
  have h1 := st 0 h0; have h2 := st 1 h1; have h3 := st 2 h2
  fin_cases k
  · exact h0
  · exact h1
  · exact h2
  · exact h3

/-- turn vector seen after a rotation: possibly mirrored and negated -/
def flip (f : Bool) (v : Fin 4 → Fin 4) : Fin 4 → Fin 4 := if f then fun l => -v (Fin.rev l) else v

theorem conj_table : ∀ b a : Fin 3, ∃ a' : Fin 3, ∃ f : Bool, ∀ c : Fin 4, ∀ i : Fin 24,
    lay a' c (r b c i) = (if f then Fin.rev (lay a c i) else lay a c i) ∧
    ∀ k : Fin 4, r b c ((r a c)^[k.val] i) = (r a' c)^[(if f then -k else k).val] (r b c i) := by
  decide +kernel

theorem whole_one_apply (b c i) : whole b 1 c i = r b c i := rfl

theorem conj_one (b a : Fin 3) : ∃ a' f, ∀ v, whole b 1 * turn a v = turn a' (flip f v) * whole b 1 := by
  obtain ⟨a', f, h⟩ := conj_table b a
  refine ⟨a', f, fun v => ?_⟩
  funext c; ext i
  simp only [Pi.mul_apply, Perm.mul_apply, whole_one_apply, turn_apply, turnFun]
  rw [(h c i).2, (h c i).1]
  cases f <;> simp [flip]

theorem flip_flip (f g v) : flip f (flip g v) = flip (xor f g) v := by
  cases f <;> cases g <;> simp [flip]

theorem Rot.conj {ρ} (h : Rot ρ) (a : Fin 3) : ∃ a' f, ∀ v, ρ * turn a v = turn a' (flip f v) * ρ := by
  induction h with
  | one => exact ⟨a, false, fun v => by simp [flip]⟩
  | step b ρ _ ih =>
    obtain ⟨a1, f1, h1⟩ := ih
    obtain ⟨a2, f2, h2⟩ := conj_one b a1
    exact ⟨a2, xor f2 f1, fun v => by rw [mul_assoc, h1, ← mul_assoc, h2, flip_flip, mul_assoc]⟩

/-! ## Metrics and canonical words -/
/-- which contiguous blocks `lo..hi` count as one move -/
structure Metric where
  ok : Fin 4 → Fin 4 → Bool
  cost : Fr → ℕ
  cost_zero : ∀ w, cost w = 0 ↔ w = 0
  cost_le : ∀ w, cost w ≤ 3
  cost_add : ∀ w u, cost u ≤ 1 → cost (w + u) ≤ cost w + 1
  cost_move : ∀ lo hi, ok lo hi = true → ∀ (t : Fin 4) (f : Bool),
    cost (reduce (flip f fun l => if lo ≤ l ∧ l ≤ hi then t else 0)) ≤ 1

variable (M : Metric)

/-- `Can M n a g`: `g` is a canonical word of total cost `n` whose last axis is `a` -/
inductive Can : ℕ → Fin 3 → Gam → Prop
  | first (a w) : w ≠ 0 → Can (M.cost w) a (ft a w)
  | step (n b g a w) : Can n b g → b ≠ a → w ≠ 0 → Can (n + M.cost w) a (g * ft a w)

def Ball (d : ℕ) (g : Gam) : Prop := g = 1 ∨ ∃ n ≤ d, ∃ a, Can M n a g

theorem Ball.mono {d e g} (h : Ball M d g) (hde : d ≤ e) : Ball M e g := by
  rcases h with h | ⟨n, hn, a, h⟩
  · exact Or.inl h
  · exact Or.inr ⟨n, hn.trans hde, a, h⟩

theorem Ball.step {d g} (h : Ball M d g) (a u) (hu : M.cost u ≤ 1) : Ball M (d + 1) (g * ft a u) := by
  by_cases hu0 : u = 0
  · subst hu0; rw [ft_zero, mul_one]; exact h.mono M (Nat.le_succ d)
  rcases h with rfl | ⟨n, hn, b, h⟩
  · rw [one_mul]; exact Or.inr ⟨_, by omega, a, Can.first a u hu0⟩
  by_cases hab : b = a
  · subst hab
    cases h with
    | first _ w hw =>
      rw [← ft_add]
      by_cases h0 : w + u = 0
      · rw [h0, ft_zero]; exact Or.inl rfl
      · exact Or.inr ⟨_, by have := M.cost_add w u hu; omega, b, Can.first _ _ h0⟩
    | step n c g _ w hg hc hw =>
      rw [mul_assoc, ← ft_add]
      by_cases h0 : w + u = 0
      · rw [h0, ft_zero, mul_one]; exact Or.inr ⟨n, by omega, c, hg⟩
      · exact Or.inr ⟨_, by have := M.cost_add w u hu; omega, b, Can.step _ _ _ _ _ hg hc h0⟩
  · exact Or.inr ⟨_, by omega, a, Can.step _ _ _ _ _ h hab hu0⟩

/-- normal form: `d` moves = canonical word of cost `≤ d`, then a rotation -/
theorem normal_form (bs : List Block) (h : ∀ b ∈ bs, M.ok b.lo b.hi = true) :
    ∃ g ρ, Ball M bs.length g ∧ Rot ρ ∧ (bs.map Block.perm).prod = g * ρ := by
  induction bs using List.reverseRecOn with
  | nil => exact ⟨1, 1, Or.inl rfl, Rot.one, by simp⟩
  | append_singleton bs b ih =>
    obtain ⟨g, ρ, hg, hρ, e⟩ := ih fun x hx => h x (by simp [hx])
    obtain ⟨a', f, hc⟩ := hρ.conj b.axis
    refine ⟨g * ft a' (reduce (flip f b.vec)), whole a' (flip f b.vec 0) * ρ, ?_, hρ.whole_mul _ _, ?_⟩
    · rw [List.length_append, List.length_singleton]
      exact hg.step M _ _ (M.cost_move _ _ (h b (by simp)) b.t f)
    · rw [List.map_append, List.prod_append, e, List.map_singleton, List.prod_singleton, Block.perm,
        mul_assoc, hc, turn_reduce]
      simp only [mul_assoc]

/-! ## Counting canonical words -/
/-- number of non-trivial axis elements of cost `c` -/
def num (c : ℕ) : ℕ := (Finset.univ.filter fun w : Fr => w ≠ 0 ∧ M.cost w = c).card

/-- bound for canonical words of cost `n` ending on a given axis -/
def cnt (A1 A2 A3 : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => A1
  | 2 => A2 + 2 * (A1 * cnt A1 A2 A3 1)
  | 3 => A3 + 2 * (A1 * cnt A1 A2 A3 2 + A2 * cnt A1 A2 A3 1)
  | n + 4 => 2 * (A1 * cnt A1 A2 A3 (n + 3) + A2 * cnt A1 A2 A3 (n + 2) + A3 * cnt A1 A2 A3 (n + 1))

theorem Can.pos {n a g} (h : Can M n a g) : 0 < n := by
  cases h with
  | first _ w hw => exact Nat.pos_of_ne_zero fun h => hw ((M.cost_zero w).1 h)
  | step n b g _ w _ _ hw =>
    have : M.cost w ≠ 0 := fun h => hw ((M.cost_zero w).1 h)
    omega

open Classical in
/-- cover for words of cost `n` ending on axis `a` with last syllable of cost `c` -/
theorem cover_syll (n c : ℕ) (a : Fin 3) (S : Fin 3 → Finset Gam) (B : ℕ)
    (hS : ∀ b, (S b).card ≤ B) (hc : ∀ b g, Can M n b g → g ∈ S b) :
    ∃ T : Finset Gam, T.card ≤ num M c * (2 * B) ∧
      ∀ b g w, Can M n b g → b ≠ a → w ≠ 0 → M.cost w = c → g * ft a w ∈ T := by
  refine ⟨(Finset.univ.filter fun w : Fr => w ≠ 0 ∧ M.cost w = c).biUnion fun w =>
    (Finset.univ.filter fun b : Fin 3 => b ≠ a).biUnion fun b => (S b).image (· * ft a w), ?_, ?_⟩
  · refine Finset.card_biUnion_le_card_mul _ _ _ fun w _ => ?_
    have h2 : (Finset.univ.filter fun b : Fin 3 => b ≠ a).card = 2 := by fin_cases a <;> decide
    rw [← h2]
    exact Finset.card_biUnion_le_card_mul _ _ _ fun b _ => Finset.card_image_le.trans (hS b)
  · intro b g w hg hb hw hcw
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨w, ⟨hw, hcw⟩, b, hb, g, hc b g hg, rfl⟩

open Classical in
theorem cover (n : ℕ) : ∀ a, ∃ S : Finset Gam, S.card ≤ cnt (num M 1) (num M 2) (num M 3) n ∧
    ∀ g, Can M n a g → g ∈ S := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro a
  -- words with a last syllable of cost c after a non-empty prefix
  have syl : ∀ c, ∃ T : Finset Gam, (T.card ≤ if 0 < c ∧ c < n then
      num M c * (2 * cnt (num M 1) (num M 2) (num M 3) (n - c)) else 0) ∧
      ∀ b g w, 0 < c → c < n → Can M (n - c) b g → b ≠ a → w ≠ 0 → M.cost w = c → g * ft a w ∈ T := by
    intro c
    by_cases hc : 0 < c ∧ c < n
    · choose S h1 h2 using ih (n - c) (by omega)
      obtain ⟨T, h3, h4⟩ := cover_syll M (n - c) c a S _ h1 h2
      exact ⟨T, by rwa [ite_eq_left hc], fun b g w _ _ => h4 b g w⟩
    · exact ⟨∅, by simp, fun b g w h h' => absurd ⟨h, h'⟩ hc⟩
  obtain ⟨T1, c1, m1⟩ := syl 1
  obtain ⟨T2, c2, m2⟩ := syl 2
  obtain ⟨T3, c3, m3⟩ := syl 3
  let F := (Finset.univ.filter fun w : Fr => w ≠ 0 ∧ M.cost w = n).image (ft a)
  have hF : F.card ≤ num M n := Finset.card_image_le
  refine ⟨F ∪ (T1 ∪ (T2 ∪ T3)), ?_, ?_⟩
  · have hU : (F ∪ (T1 ∪ (T2 ∪ T3))).card ≤ F.card + (T1.card + (T2.card + T3.card)) :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_left ((Finset.card_union_le _ _).trans
        (Nat.add_le_add_left (Finset.card_union_le _ _) _)) _)
    refine hU.trans ?_
    match n, hF, c1, c2, c3 with
    | 0, hF, c1, c2, c3 =>
      have h0 : num M 0 = 0 := by
        unfold num; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        rintro w - ⟨h, h'⟩; exact h ((M.cost_zero w).1 h')
      have c1' : T1.card ≤ 0 := by simpa using c1
      have c2' : T2.card ≤ 0 := by simpa using c2
      have c3' : T3.card ≤ 0 := by simpa using c3
      simp only [cnt]; omega
    | 1, hF, c1, c2, c3 => simp at c1 c2 c3; simp [cnt, c1, c2, c3]; omega
    | 2, hF, c1, c2, c3 => simp at c1 c2 c3; simp [cnt, c2, c3] at *; nlinarith
    | 3, hF, c1, c2, c3 => simp at c1 c2 c3; simp [cnt, c3] at *; nlinarith
    | n + 4, hF, c1, c2, c3 =>
      have h0 : num M (n + 4) = 0 := by
        unfold num; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        rintro w - ⟨-, h'⟩; have := M.cost_le w; omega
      rw [ite_eq_left (by omega)] at c1 c2 c3
      rw [show n + 4 - 1 = n + 3 by omega] at c1
      rw [show n + 4 - 2 = n + 2 by omega] at c2
      rw [show n + 4 - 3 = n + 1 by omega] at c3
      rw [cnt]; nlinarith
  · intro g hg
    generalize hm : n = m at hg
    cases hg with
    | first _ w hw =>
      exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨w, by simp [hw, hm], rfl⟩)
    | step k b g _ w hg hb hw =>
      have hk := hg.pos M
      have h0 : M.cost w ≠ 0 := fun h => hw ((M.cost_zero w).1 h)
      have h3 := M.cost_le w
      have hk' : Can M (n - M.cost w) b g := by rwa [show n - M.cost w = k by omega]
      refine Finset.mem_union_right _ ?_
      rcases (by omega : M.cost w = 1 ∨ M.cost w = 2 ∨ M.cost w = 3) with h | h | h
      · exact Finset.mem_union_left _ (m1 b g w (by omega) (by omega) (h ▸ hk') hb hw h)
      · exact Finset.mem_union_right _ (Finset.mem_union_left _
          (m2 b g w (by omega) (by omega) (h ▸ hk') hb hw h))
      · exact Finset.mem_union_right _ (Finset.mem_union_right _
          (m3 b g w (by omega) (by omega) (h ▸ hk') hb hw h))

/-- total bound for the ball of radius `d` -/
def ballBound (A1 A2 A3 d : ℕ) : ℕ := 1 + ∑ n ∈ Finset.range (d + 1), 3 * cnt A1 A2 A3 n

open Classical in
theorem ball_cover (d : ℕ) : ∃ S : Finset Gam,
    S.card ≤ ballBound (num M 1) (num M 2) (num M 3) d ∧ ∀ g, Ball M d g → g ∈ S := by
  choose S h1 h2 using cover M
  refine ⟨{1} ∪ (Finset.range (d + 1)).biUnion fun n => Finset.univ.biUnion (S n), ?_, ?_⟩
  · refine (Finset.card_union_le _ _).trans ?_
    rw [Finset.card_singleton]
    refine Nat.add_le_add_left (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun n _ => ?_)) _
    exact (Finset.card_biUnion_le_card_mul Finset.univ (S n) _ fun a _ => h1 n a).trans (by simp)
  · rintro g (rfl | ⟨n, hn, a, h⟩)
    · simp
    · refine Finset.mem_union_right _ ?_
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_univ, true_and]
      exact ⟨n, by omega, a, h2 n a g h⟩

end Cube4
