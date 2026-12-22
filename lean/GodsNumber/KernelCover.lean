import GodsNumber.Checks
import GodsNumber.PerCornerCover

/-! # BTM ≥ 30 with the kernel as the only judge

`GodsNumber.PerCornerCover` reduces BTM ≥ 30 to one inequality between two numbers and settles that inequality with
`native_decide`, which trusts the Lean compiler. This file proves the same theorem with `decide +kernel` instead, so it
rests on the three standard axioms alone (see `#print axioms` at the end).

* **Fewer classes.** The seven places for the moving corners get the colours `0 0 0 0 0 1 1` instead of
  `0 0 0 0 1 2 2`. This leaves `21 * 729 = 15309` classes of `5! * 2! = 240` corner states, and each class is a union of
  five classes of `PerCornerCover` (`InSmall`). The least-hit class still has fewer words than positions: the ratio is
  0.9536. (For slice turns at cost 32 the ratio is above 1, so SSTM ≥ 33 does not follow in this way.)
* **Packed numbers.** The kernel sees an array as a list, but it has fast arithmetic for large numbers. The 729 counts
  that belong to one pattern are written into one number, 160 bits for each (`pack`). Sums and multiples then work on
  all of them at once, and a turn becomes a few masks and shifts (`Move`, `runP_eq`).
* **Correctness.** `count_eq` says that the packed computation is the recurrence `ballCount` of `PerCornerCover`.
  No slot overflows, because there are at most `40 ^ n` words of cost `n` (`prefix_bound`).
* **The number.** `packed_count` is evaluated by the kernel, in about 8 seconds and with 5.5 GB of memory.

The tables `merge` and `patTurn` and the words `smallWords` come from `kernel_cover_gen.py`. They are not trusted: every
property that is used is checked here. -/
namespace Cube4
namespace Packed
open Equiv

/-! ## 1. Packed vectors -/

/-- the numbers `f 0, …, f (n - 1)` written into one number, 160 bits for each -/
def pack (f : ℕ → ℕ) (n : ℕ) : ℕ := ∑ c ∈ Finset.range n, f c * 2 ^ (160 * c)

theorem pack_congr {f g : ℕ → ℕ} {n : ℕ} (h : ∀ c < n, f c = g c) : pack f n = pack g n :=
  Finset.sum_congr rfl fun c hc => by rw [h c (Finset.mem_range.1 hc)]

theorem pack_succ (f : ℕ → ℕ) (n : ℕ) : pack f (n + 1) = pack f n + f n * 2 ^ (160 * n) :=
  Finset.sum_range_succ _ _

theorem pack_append (f : ℕ → ℕ) (m n : ℕ) :
    pack f (m + n) = pack f m + pack (fun c => f (m + c)) n * 2 ^ (160 * m) := by
  simp only [pack, Finset.sum_range_add, Finset.sum_mul, mul_add, pow_add, mul_assoc, mul_comm (2 ^ (160 * m))]

/- Sums and multiples are stated with the functions that the kernel computes with. For a literal number of slots it must
not have to compare `Nat.mul k (pack f 729)` with `k * pack f 729`, because it would start to evaluate the sum. -/
theorem pack_add (f g : ℕ → ℕ) (n : ℕ) : Nat.add (pack f n) (pack g n) = pack (fun c => f c + g c) n := by
  show pack f n + pack g n = _
  simp only [pack, add_mul, Finset.sum_add_distrib]

theorem pack_mul (k : ℕ) (f : ℕ → ℕ) (n : ℕ) : Nat.mul k (pack f n) = pack (fun c => k * f c) n := by
  show k * pack f n = _
  simp only [pack, Finset.mul_sum, mul_assoc]

theorem pack_lt {f : ℕ → ℕ} {n : ℕ} (h : ∀ c < n, f c < 2 ^ 160) : pack f n < 2 ^ (160 * n) := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    have h1 := ih fun c hc => h c (by omega)
    have h2 := Nat.mul_le_mul_right (2 ^ (160 * n)) (Nat.succ_le_of_lt (h n (by omega)))
    rw [pack_succ, show 160 * (n + 1) = 160 + 160 * n by ring, pow_add]
    rw [Nat.succ_mul] at h2
    omega

/-- reading slot `c` -/
theorem pack_get {f : ℕ → ℕ} {n c : ℕ} (h : ∀ c < n, f c < 2 ^ 160) (hc : c < n) :
    (pack f n >>> (160 * c)) % 2 ^ 160 = f c := by
  obtain ⟨m, rfl⟩ : ∃ m, n = c + (1 + m) := ⟨n - c - 1, by omega⟩
  have h1 : pack f c < 2 ^ (160 * c) := pack_lt fun c hc => h c (by omega)
  have h2 : pack (fun i => f (c + i)) 1 = f c := by simp [pack]
  rw [pack_append, Nat.shiftRight_eq_div_pow, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _),
    Nat.div_eq_of_lt h1, zero_add, pack_append, h2, mul_one, Nat.add_mul_mod_self_right,
    Nat.mod_eq_of_lt (h c hc)]

/-! ### Masks -/

theorem land_split {m a b : ℕ} (x y : ℕ) (ha : a < 2 ^ m) (hb : b < 2 ^ m) :
    (a + x * 2 ^ m) &&& (b + y * 2 ^ m) = (a &&& b) + (x &&& y) * 2 ^ m := by
  have h1 : ((a + x * 2 ^ m) &&& (b + y * 2 ^ m)) % 2 ^ m = a &&& b := by
    rw [Nat.and_mod_two_pow, Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha,
      Nat.mod_eq_of_lt hb]
  have h2 : ((a + x * 2 ^ m) &&& (b + y * 2 ^ m)) / 2 ^ m = x &&& y := by
    rw [Nat.and_div_two_pow, Nat.add_mul_div_right _ _ (Nat.two_pow_pos m),
      Nat.add_mul_div_right _ _ (Nat.two_pow_pos m), Nat.div_eq_of_lt ha, Nat.div_eq_of_lt hb, zero_add, zero_add]
  have h3 := Nat.mod_add_div ((a + x * 2 ^ m) &&& (b + y * 2 ^ m)) (2 ^ m)
  rw [h1, h2, mul_comm] at h3
  exact h3.symm

/-- all ones in the slots where `S` holds -/
def full (S : ℕ → Bool) (c : ℕ) : ℕ := cond (S c) (2 ^ 160 - 1) 0

theorem full_lt (S : ℕ → Bool) (c : ℕ) : full S c < 2 ^ 160 := by
  unfold full; cases S c <;> decide

/-- a mask keeps the slots where `S` holds and clears the others -/
theorem pack_land {f : ℕ → ℕ} (S : ℕ → Bool) {n : ℕ} (h : ∀ c < n, f c < 2 ^ 160) :
    pack f n &&& pack (full S) n = pack (fun c => (S c).toNat * f c) n := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    have h1 : ∀ c < n, f c < 2 ^ 160 := fun c hc => h c (by omega)
    rw [pack_succ, pack_succ, pack_succ, land_split _ _ (pack_lt h1) (pack_lt fun c _ => full_lt S c), ih h1]
    congr 2
    unfold full
    cases S n
    · simp
    · rw [Bool.cond_true, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (h n (by omega))]; simp

/-- the mask of those slots `s, …, s + 3 ^ k - 1` at which `S` holds, put together from three thirds -/
def mask (S : ℕ → Bool) : ℕ → ℕ → ℕ
  | 0, s => cond (S s) (2 ^ 160 - 1) 0
  | k + 1, s => Nat.add (mask S k s) (Nat.mul (Nat.add (mask S k (Nat.add s (3 ^ k)))
      (Nat.mul (mask S k (Nat.add s (Nat.add (3 ^ k) (3 ^ k)))) (2 ^ (160 * 3 ^ k)))) (2 ^ (160 * 3 ^ k)))

theorem mask_eq (S : ℕ → Bool) (k : ℕ) : ∀ s, mask S k s = pack (fun c => full S (s + c)) (3 ^ k) := by
  induction k with
  | zero => intro s; simp [mask, pack, full]
  | succ k ih =>
    intro s
    rw [show 3 ^ (k + 1) = 3 ^ k + (3 ^ k + 3 ^ k) by ring, pack_append, pack_append]
    simp only [mask, ih, Nat.add_eq, Nat.mul_eq, add_assoc]

theorem mask_full (S : ℕ → Bool) : mask S 6 0 = pack (full S) 729 := by
  rw [mask_eq]
  exact pack_congr fun c _ => by rw [zero_add]

/-! ## 2. Rearranging the slots -/

/-- a rearrangement of the 729 slots: the content of slot `c` goes to slot `fwd c`, `bwd` is the inverse, and a slot
stays, goes up by one of the distances `ups`, or goes down by one of the distances `downs` -/
structure Move where
  fwd : ℕ → ℕ
  bwd : ℕ → ℕ
  ups : List ℕ
  downs : List ℕ

/-- a rearrangement as masks and shifts -/
structure Prog where
  stay : ℕ
  ups : List (ℕ × ℕ)
  downs : List (ℕ × ℕ)

def Move.prog (m : Move) : Prog :=
  ⟨mask (fun c => Nat.beq (m.fwd c) c) 6 0,
   m.ups.map fun k => (mask (fun c => Nat.beq (m.fwd c) (Nat.add c k)) 6 0, 160 * k),
   m.downs.map fun k => (mask (fun c => Nat.beq c (Nat.add (m.fwd c) k)) 6 0, 160 * k)⟩

/-- `k n`, with `n` evaluated first -/
def seqNat {β : Type} (n : ℕ) (k : ℕ → β) : β := match n with | 0 => k 0 | m + 1 => k (Nat.succ m)
theorem seqNat_eq {β : Type} (n : ℕ) (k : ℕ → β) : seqNat n k = k n := by cases n <;> rfl

def upSum (v : ℕ) : List (ℕ × ℕ) → ℕ → ℕ
  | [], r => r
  | (m, s) :: l, r => upSum v l (Nat.add r (Nat.shiftLeft (Nat.land v m) s))
def downSum (v : ℕ) : List (ℕ × ℕ) → ℕ → ℕ
  | [], r => r
  | (m, s) :: l, r => downSum v l (Nat.add r (Nat.shiftRight (Nat.land v m) s))
/-- one rearrangement after the other -/
def runP : List Prog → ℕ → ℕ
  | [], v => v
  | p :: ps, v => seqNat v fun v => runP ps (downSum v p.downs (upSum v p.ups (Nat.land v p.stay)))

/-- how many of the distances in `l` lead from slot `c` up to slot `d` -/
def hits (c d : ℕ) : List ℕ → ℕ
  | [] => 0
  | k :: l => Nat.add (Nat.beq d (Nat.add c k)).toNat (hits c d l)
/-- `fwd` and `bwd` are inverse to each other on the slots, and exactly one mask contains slot `c` -/
def Move.check (m : Move) (c : ℕ) : Bool :=
  Nat.blt (m.fwd c) 729 && Nat.blt (m.bwd c) 729 && Nat.beq (m.bwd (m.fwd c)) c && Nat.beq (m.fwd (m.bwd c)) c &&
    Nat.beq (Nat.add (Nat.beq (m.fwd c) c).toNat (Nat.add (hits c (m.fwd c) m.ups) (hits (m.fwd c) c m.downs))) 1
abbrev Move.Ok (m : Move) : Prop := (List.range 729).all m.check = true

theorem Move.Ok.spec {m : Move} (h : m.Ok) {c : ℕ} (hc : c < 729) : m.fwd c < 729 ∧ m.bwd c < 729 ∧
    m.bwd (m.fwd c) = c ∧ m.fwd (m.bwd c) = c ∧
    (Nat.beq (m.fwd c) c).toNat + (hits c (m.fwd c) m.ups + hits (m.fwd c) c m.downs) = 1 := by
  have h1 := List.all_eq_true.1 h c (List.mem_range.2 hc)
  simp only [Move.check, Bool.and_eq_true, Nat.blt_eq] at h1
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h1
  exact ⟨h1, h2, Nat.eq_of_beq_eq_true h3, Nat.eq_of_beq_eq_true h4, Nat.eq_of_beq_eq_true h5⟩

/-- the vector with the content of slot `c` in slot `t c` -/
def push (t f : ℕ → ℕ) : ℕ := ∑ c ∈ Finset.range 729, f c * 2 ^ (160 * t c)

theorem push_add (t f g : ℕ → ℕ) : push t f + push t g = push t fun c => f c + g c := by
  simp only [push, add_mul, Finset.sum_add_distrib]

theorem push_eq {t h : ℕ → ℕ} (f : ℕ → ℕ) (h1 : ∀ c < 729, t c < 729) (h2 : ∀ c < 729, h c < 729)
    (h3 : ∀ c < 729, h (t c) = c) (h4 : ∀ c < 729, t (h c) = c) : push t f = pack (fun c => f (h c)) 729 := by
  refine Finset.sum_nbij' t h (fun c hc => ?_) (fun c hc => ?_) (fun c hc => ?_) (fun c hc => ?_) fun c hc => ?_
  all_goals have hc := Finset.mem_range.1 hc
  · exact Finset.mem_range.2 (h1 c hc)
  · exact Finset.mem_range.2 (h2 c hc)
  · exact h3 c hc
  · exact h4 c hc
  · show _ = f (h (t c)) * _
    rw [h3 c hc]

section
variable (t : ℕ → ℕ) {f : ℕ → ℕ} (hf : ∀ c < 729, f c < 2 ^ 160)
include hf

theorem stay_eq : Nat.land (pack f 729) (mask (fun c => Nat.beq (t c) c) 6 0) =
    push t fun c => (Nat.beq (t c) c).toNat * f c := by
  show pack f 729 &&& _ = _
  rw [mask_full, pack_land _ hf]
  refine Finset.sum_congr rfl fun c _ => ?_
  cases h : Nat.beq (t c) c
  · simp [h]
  · simp only [h]; rw [Nat.eq_of_beq_eq_true h]

theorem up_eq (k : ℕ) : Nat.shiftLeft (Nat.land (pack f 729) (mask (fun c => Nat.beq (t c) (Nat.add c k)) 6 0))
    (160 * k) = push t fun c => (Nat.beq (t c) (Nat.add c k)).toNat * f c := by
  show (pack f 729 &&& _) <<< _ = _
  rw [mask_full, pack_land _ hf, Nat.shiftLeft_eq, pack, push, Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ => ?_
  cases h : Nat.beq (t c) (Nat.add c k)
  · simp
  · rw [Nat.eq_of_beq_eq_true h, Nat.add_eq, mul_add, pow_add, mul_assoc]

theorem down_eq (k : ℕ) : Nat.shiftRight (Nat.land (pack f 729) (mask (fun c => Nat.beq c (Nat.add (t c) k)) 6 0))
    (160 * k) = push t fun c => (Nat.beq c (Nat.add (t c) k)).toNat * f c := by
  show (pack f 729 &&& _) >>> _ = _
  rw [mask_full, pack_land _ hf, Nat.shiftRight_eq_div_pow]
  refine Nat.div_eq_of_eq_mul_left (Nat.two_pow_pos _) ?_
  rw [pack, push, Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ => ?_
  cases h : Nat.beq c (Nat.add (t c) k)
  · simp
  · have e : c = t c + k := Nat.eq_of_beq_eq_true h
    have e2 : 160 * c = 160 * t c + 160 * k := by omega
    rw [e2, pow_add]; ring

theorem upSum_eq (l : List ℕ) : ∀ g : ℕ → ℕ,
    upSum (pack f 729) (l.map fun k => (mask (fun c => Nat.beq (t c) (Nat.add c k)) 6 0, 160 * k)) (push t g) =
      push t fun c => g c + hits c (t c) l * f c := by
  induction l with
  | nil => intro g; simp [upSum, hits]
  | cons k l ih =>
    intro g
    rw [List.map_cons, upSum, up_eq t hf, Nat.add_eq, push_add, ih]
    congr 1; funext c
    simp only [hits, Nat.add_eq]; ring

theorem downSum_eq (l : List ℕ) : ∀ g : ℕ → ℕ,
    downSum (pack f 729) (l.map fun k => (mask (fun c => Nat.beq c (Nat.add (t c) k)) 6 0, 160 * k)) (push t g) =
      push t fun c => g c + hits (t c) c l * f c := by
  induction l with
  | nil => intro g; simp [downSum, hits]
  | cons k l ih =>
    intro g
    rw [List.map_cons, downSum, down_eq t hf, Nat.add_eq, push_add, ih]
    congr 1; funext c
    simp only [hits, Nat.add_eq]; ring

end

/-- the masks and shifts of `m` carry out the rearrangement `m` -/
theorem prog_eq {m : Move} (hm : m.Ok) {f : ℕ → ℕ} (hf : ∀ c < 729, f c < 2 ^ 160) :
    downSum (pack f 729) m.prog.downs (upSum (pack f 729) m.prog.ups (Nat.land (pack f 729) m.prog.stay)) =
      pack (fun c => f (m.bwd c)) 729 := by
  rw [← push_eq f (fun c hc => (hm.spec hc).1) (fun c hc => (hm.spec hc).2.1) (fun c hc => (hm.spec hc).2.2.1)
    fun c hc => (hm.spec hc).2.2.2.1]
  simp only [Move.prog]
  rw [stay_eq m.fwd hf, upSum_eq m.fwd hf, downSum_eq m.fwd hf]
  refine Finset.sum_congr rfl fun c hc => ?_
  have h := (hm.spec (Finset.mem_range.1 hc)).2.2.2.2
  beta_reduce
  rw [← add_mul, ← add_mul, add_assoc, h, one_mul]

/-- the slot whose content is in slot `c` after the rearrangements in `l` -/
def pull : List Move → ℕ → ℕ
  | [], c => c
  | m :: l, c => m.bwd (pull l c)

theorem runP_eq (l : List Move) (hl : ∀ m ∈ l, m.Ok) : ∀ f : ℕ → ℕ, (∀ c < 729, f c < 2 ^ 160) →
    runP (l.map Move.prog) (pack f 729) = pack (fun c => f (pull l c)) 729 := by
  induction l with
  | nil => intro f _; rfl
  | cons m l ih =>
    intro f hf
    have hm := hl m (by simp)
    rw [List.map_cons, runP, seqNat_eq, prog_eq hm hf,
      ih (fun m h => hl m (by simp [h])) _ fun c hc => hf _ (hm.spec hc).2.1]
    rfl

/-! ### The turns on twist codes

A twist code has the base-3 digits `o 0, …, o 5`, and the seventh twist is minus their sum. A turn is made of steps that
change one or two digits, because each of these needs at most four distances. -/

/-- digit `i` of `c` -/
def dig (i c : ℕ) : ℕ := Nat.mod (Nat.div c (Nat.pow 3 i)) 3
/-- `c` with digit `i` replaced by `d` -/
def put (i d c : ℕ) : ℕ := Nat.add (Nat.sub c (Nat.mul (dig i c) (Nat.pow 3 i))) (Nat.mul d (Nat.pow 3 i))
def swapDig (i j c : ℕ) : ℕ := put i (dig j c) (put j (dig i c) c)
def addDig (i k c : ℕ) : ℕ := put i (Nat.mod (Nat.add (dig i c) k) 3) c
def digSum (c : ℕ) : ℕ :=
  Nat.add (dig 0 c) (Nat.add (dig 1 c) (Nat.add (dig 2 c) (Nat.add (dig 3 c) (Nat.add (dig 4 c) (dig 5 c)))))
def lastDig (i c : ℕ) : ℕ := put i (Nat.mod (Nat.mul 2 (digSum c)) 3) c

/-- exchange the digits `i < j` -/
def swapM (i j : ℕ) : Move :=
  ⟨swapDig i j, swapDig i j, [3 ^ j - 3 ^ i, 2 * (3 ^ j - 3 ^ i)], [3 ^ j - 3 ^ i, 2 * (3 ^ j - 3 ^ i)]⟩
/-- the content of the slot with 1 more in digit `i` -/
def add1M (i : ℕ) : Move := ⟨addDig i 2, addDig i 1, [2 * 3 ^ i], [3 ^ i]⟩
/-- the content of the slot with 2 more in digit `i` -/
def add2M (i : ℕ) : Move := ⟨addDig i 1, addDig i 2, [3 ^ i], [2 * 3 ^ i]⟩
/-- exchange digit `i` with the seventh twist -/
def lastM (i : ℕ) : Move := ⟨lastDig i, lastDig i, [3 ^ i, 2 * 3 ^ i], [3 ^ i, 2 * 3 ^ i]⟩

/-- a quarter turn about axis `a` -/
def quarter (a : Fin 3) : List Move := match a with
  | 0 => [swapM 2 3, swapM 0 2, swapM 0 1]
  | 1 => [add1M 5, add2M 4, add2M 1, add1M 0, swapM 4 5, swapM 1 5, swapM 0 1]
  | 2 => [add1M 4, add1M 2, add2M 0, swapM 0 4, swapM 0 2, lastM 2]
/-- a half turn about axis `a` -/
def half (a : Fin 3) : List Move := match a with
  | 0 => [swapM 1 2, swapM 0 3]
  | 1 => [swapM 1 4, swapM 0 5]
  | 2 => [swapM 2 4, lastM 0]

theorem quarter_ok : ∀ a : Fin 3, ∀ m ∈ quarter a, m.Ok := by decide +kernel
theorem half_ok : ∀ a : Fin 3, ∀ m ∈ half a, m.Ok := by decide +kernel
theorem quarter_pull : ∀ a : Fin 3, ∀ c : Fin 729, pull (quarter a) c = codeTurn a c := by decide +kernel
theorem half_pull : ∀ a : Fin 3, ∀ c : Fin 729, pull (half a) c = codeTurn a (codeTurn a c) := by decide +kernel

/-! ## 3. The small quotient -/

/-- the 105 patterns of `PerCornerCover` with the colours 0 and 1 identified: 21 patterns, in lexicographic order -/
def merge : List ℕ :=
  [0, 1, 2, 0, 1, 2, 3, 4, 3, 4, 5, 5, 0, 1, 2, 3, 4, 5, 6, 7, 6, 7, 8, 8, 6, 7, 8, 9, 9, 9, 0, 1, 2, 3, 4, 5, 6, 7,
   8, 9, 10, 11, 10, 11, 12, 12, 10, 11, 12, 13, 13, 13, 10, 11, 12, 13, 14, 14, 14, 14, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9,
   10, 11, 12, 13, 14, 15, 16, 15, 16, 17, 17, 15, 16, 17, 18, 18, 18, 15, 16, 17, 18, 19, 19, 19, 19, 15, 16, 17, 18,
   19, 20, 20, 20, 20, 20]
/-- quarter turns on the 21 patterns -/
def patTurn (a : Fin 3) : List ℕ := match a with
  | 0 => [0, 1, 2, 6, 7, 8, 15, 16, 17, 19, 3, 4, 5, 9, 18, 10, 11, 12, 14, 20, 13]
  | 1 => [10, 0, 11, 3, 13, 4, 6, 14, 7, 9, 15, 20, 16, 18, 19, 1, 12, 2, 5, 8, 17]
  | 2 => [2, 17, 16, 5, 4, 18, 1, 0, 15, 3, 12, 11, 20, 13, 10, 8, 7, 19, 9, 6, 14]

theorem merge_turn : ∀ a : Fin 3, ∀ k : Fin 105,
    merge.getD (patternTurn a k) 0 = (patTurn a).getD (merge.getD k 0) 0 := by decide +kernel

/-- quarter turns on the small quotient, whose elements are pairs of a pattern number and a twist code -/
def smallStep (a : Fin 3) (x : ℕ × ℕ) : ℕ × ℕ := ((patTurn a).getD x.1 0, codeTurn a x.2)
def smallOne (x : ℕ × ℕ) : ℕ := if x = (0, 0) then 1 else 0
/-- `σ` is a corner state in class `x`: one of the five classes of `PerCornerCover` that are merged into `x` has it -/
def InSmall (x : ℕ × ℕ) (σ : Perm (Fin 24)) : Prop :=
  ∃ y : Fin NQ, InClass y σ ∧ (merge.getD (y.val / 729) 0, y.val % 729) = x

theorem InSmall.step (a : Fin 3) (x : ℕ × ℕ) (σ : Perm (Fin 24)) (h : InSmall x σ) :
    InSmall (smallStep a x) (cornerStep a σ) := by
  obtain ⟨y, h, rfl⟩ := h
  refine ⟨classStep a y, h.step a y σ, ?_⟩
  have hx : y.val / 729 < 105 := by have := y.isLt; unfold NQ at this; omega
  have p1 := (patternTurn_ok a ⟨_, hx⟩).1
  have c1 := (codeTurn_ok a ⟨_, Nat.mod_lt y.val (by omega : 729 > 0)⟩).1
  simp only at p1 c1
  have v : (classStep a y).val = patternTurn a (y.val / 729) * 729 + codeTurn a (y.val % 729) :=
    Nat.mod_eq_of_lt (by unfold NQ; omega)
  rw [v, show (patternTurn a (y.val / 729) * 729 + codeTurn a (y.val % 729)) / 729 =
    patternTurn a (y.val / 729) by omega, show (patternTurn a (y.val / 729) * 729 +
    codeTurn a (y.val % 729)) % 729 = codeTurn a (y.val % 729) by omega, merge_turn a ⟨_, hx⟩]
  rfl

theorem InSmall.one (x : ℕ × ℕ) (h : InSmall x 1) : 1 ≤ smallOne x := by
  obtain ⟨y, h, rfl⟩ := h
  have h1 := h.one
  have h2 : y.val = 0 := by
    unfold classOne at h1
    by_contra hy
    rw [ite_eq_right hy] at h1
    omega
  rw [h2]
  decide

theorem smallOne_le (x : ℕ × ℕ) : smallOne x ≤ 1 := by unfold smallOne; split_ifs <;> omega

/-! ## 4. The recurrence for block turns, and how large its values are -/
section bounds
variable {X : Type*}

theorem btm_lastSyll (t : X → X) (b1 b2 b3 : X → ℕ) (x : X) : lastSyll btm t b1 b2 b3 x =
    9 * b1 x + 6 * b2 x + (3 * b1 (t x) + 12 * b2 (t x) + b3 (t x)) +
      (3 * b1 (t (t x)) + 13 * b2 (t (t x))) + (3 * b1 (t (t (t x))) + 12 * b2 (t (t (t x))) + b3 (t (t (t x)))) := by
  obtain ⟨h01, h02, h03, h11, h12, h13, h21, h22, h23, h31, h32, h33⟩ := btm_cornerNum
  simp only [lastSyll, Fin.sum_univ_four, h01, h02, h03, h11, h12, h13, h21, h22, h23, h31, h32, h33]
  have e0 : t^[(-(0 : Fin 4)).val] x = x := rfl
  have e1 : t^[(-(1 : Fin 4)).val] x = t (t (t x)) := rfl
  have e2 : t^[(-(2 : Fin 4)).val] x = t (t x) := rfl
  have e3 : t^[(-(3 : Fin 4)).val] x = t x := rfl
  rw [e0, e1, e2, e3]
  ring

variable {T : Fin 3 → X → X} {δ : X → ℕ}

theorem word_bound {n : ℕ} (h : ∀ m < n + 3, ∀ a x, 1600 * prefixCount btm T δ m a x ≤ 40 ^ m) (a : Fin 3) (x : X) :
    1600 * wordCount btm T δ (n + 1) a x ≤ 30522 * 40 ^ n := by
  have h1 := h (n + 2) (by omega) a
  have h2 := h (n + 1) (by omega) a
  have h3 := h n (by omega) a
  rw [pow_add] at h1 h2
  show 1600 * lastSyll btm (T a) (prefixCount btm T δ (n + 2) a) (prefixCount btm T δ (n + 1) a)
    (prefixCount btm T δ n a) x ≤ _
  rw [btm_lastSyll]
  have a1 := h1 x; have a2 := h1 (T a x); have a3 := h1 (T a (T a x)); have a4 := h1 (T a (T a (T a x)))
  have b1 := h2 x; have b2 := h2 (T a x); have b3 := h2 (T a (T a x)); have b4 := h2 (T a (T a (T a x)))
  have c2 := h3 (T a x); have c4 := h3 (T a (T a (T a x)))
  omega

/-- there are at most `40 ^ n` prefixes of cost `n`, and `prefixCount` is shifted by 2 -/
theorem prefix_bound (hδ : ∀ x, δ x ≤ 1) (m : ℕ) : ∀ a x, 1600 * prefixCount btm T δ m a x ≤ 40 ^ m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro a x
  match m, ih with
  | 0, _ => simp [prefixCount]
  | 1, _ => simp [prefixCount]
  | 2, _ => have := hδ x; simp only [prefixCount]; omega
  | n + 3, ih =>
    have k0 := word_bound ih 0 x
    have k1 := word_bound ih 1 x
    have k2 := word_bound ih 2 x
    rw [prefixCount_succ, filter_ne, pow_add]
    fin_cases a <;> simp only <;> omega

theorem ball_bound (hδ : ∀ x, δ x ≤ 1) (d : ℕ) (x : X) : 1600 * ballCount btm T δ d x ≤ 62 * 40 ^ (d + 1) := by
  induction d with
  | zero => have := hδ x; simp [ballCount, wordCount]; omega
  | succ d ih =>
    have k0 := word_bound (T := T) (δ := δ) (n := d) (fun m _ => prefix_bound hδ m) 0 x
    have k1 := word_bound (T := T) (δ := δ) (n := d) (fun m _ => prefix_bound hδ m) 1 x
    have k2 := word_bound (T := T) (δ := δ) (n := d) (fun m _ => prefix_bound hδ m) 2 x
    unfold ballCount at ih ⊢
    rw [Finset.sum_range_succ _ (d + 1), Fin.sum_univ_three]
    rw [pow_succ] at ih ⊢
    rw [pow_succ]
    omega

end bounds

/-! ## 5. The packed recurrence

A function on the small quotient is a list of 21 packed vectors, one for each pattern. The functions `force…` evaluate
their first argument before they pass it on; otherwise the terms would grow from step to step. -/

def forceL {β : Type} : List ℕ → (List ℕ → β) → β
  | [], k => k []
  | a :: l, k => seqNat a fun a => forceL l fun l => k (a :: l)
def forceM {β : Type} : List (ℕ × ℕ) → (List (ℕ × ℕ) → β) → β
  | [], k => k []
  | (m, s) :: l, k => seqNat m fun m => seqNat s fun s => forceM l fun l => k ((m, s) :: l)
def forceP {β : Type} : List Prog → (List Prog → β) → β
  | [], k => k []
  | p :: l, k => seqNat p.stay fun a => forceM p.ups fun u => forceM p.downs fun d =>
    forceP l fun l => k (⟨a, u, d⟩ :: l)

/-- what it takes to turn about one axis by one quarter and by two: the programs for the twist codes, and for each
pattern the one that its new content comes from -/
structure Turn where
  g1 : List Prog
  g2 : List Prog
  s1 : List ℕ
  s2 : List ℕ
def turnData (a : Fin 3) : Turn :=
  ⟨(quarter a).map Move.prog, (half a).map Move.prog, patTurn a, (patTurn a).map fun k => (patTurn a).getD k 0⟩
def forceT {β : Type} (t : Turn) (k : Turn → β) : β :=
  forceP t.g1 fun g1 => forceP t.g2 fun g2 => forceL t.s1 fun s1 => forceL t.s2 fun s2 => k ⟨g1, g2, s1, s2⟩

def turnP (g : List Prog) (src V : List ℕ) : List ℕ := src.map fun k => runP g (V.getD k 0)
def add2 (u v : List ℕ) : List ℕ := List.zipWith Nat.add u v
def mix (n1 n2 n3 : ℕ) (b1 b2 b3 : List ℕ) : List ℕ :=
  add2 (b1.map (Nat.mul n1)) (add2 (b2.map (Nat.mul n2)) (b3.map (Nat.mul n3)))

/-- Words of the next cost that end on one axis, from the prefixes of cost 1, 2, 3 less. The sum in `btm_lastSyll` is
`B0 + T B1 + T² B2 + T³ B1`, where `Bq` belongs to last syllables that turn the corners by `q` quarter turns (one and
three occur equally often). It is evaluated as `B0 + W + T² (B2 + W)` with `W = T B1`. -/
def ending (t : Turn) (b1 b2 b3 : List ℕ) {β : Type} (k : List ℕ → β) : β :=
  forceL (mix 3 12 1 b1 b2 b3) fun B1 => forceL (turnP t.g1 t.s1 B1) fun W =>
  forceL (add2 (mix 3 13 0 b1 b2 b3) W) fun H => forceL (add2 (add2 (mix 9 6 0 b1 b2 b3) W) (turnP t.g2 t.s2 H)) k

/-- `n` steps of the recurrence. `x1 y1 z1` count the prefixes of the current cost that do not end on axis 0, 1, 2;
`x2 y2 z2` and `x3 y3 z3` belong to the two costs before; `ball` counts all words so far. -/
def loop (tx ty tz : Turn) : ℕ → (x1 y1 z1 x2 y2 z2 x3 y3 z3 ball : List ℕ) → List ℕ
  | 0, _, _, _, _, _, _, _, _, _, ball => ball
  | n + 1, x1, y1, z1, x2, y2, z2, x3, y3, z3, ball =>
    ending tx x1 x2 x3 fun X => ending ty y1 y2 y3 fun Y => ending tz z1 z2 z3 fun Z =>
    forceL (add2 Y Z) fun yz => forceL (add2 X Z) fun xz => forceL (add2 X Y) fun xy =>
    forceL (add2 ball (add2 X yz)) fun ball => loop tx ty tz n yz xz xy x1 y1 z1 x2 y2 z2 ball

def zeros : List ℕ := List.replicate 21 0
def ones : List ℕ := 1 :: List.replicate 20 0
def balls (d : ℕ) : List ℕ :=
  forceT (turnData 0) fun tx => forceT (turnData 1) fun ty => forceT (turnData 2) fun tz =>
  loop tx ty tz d ones ones ones zeros zeros zeros zeros zeros zeros ones
/-- the number that is evaluated: words of cost at most `d` in the class with pattern `k` and twist code `c` -/
def count (d k c : ℕ) : ℕ := ((balls d).getD k 0 >>> (160 * c)) % 2 ^ 160

/-! ## 6. The packed recurrence is the recurrence of `PerCornerCover` -/

theorem forceL_eq {β : Type} (l : List ℕ) : ∀ k : List ℕ → β, forceL l k = k l := by
  induction l with
  | nil => intro k; rfl
  | cons a l ih => intro k; rw [forceL, seqNat_eq, ih]
theorem forceM_eq {β : Type} (l : List (ℕ × ℕ)) : ∀ k : List (ℕ × ℕ) → β, forceM l k = k l := by
  induction l with
  | nil => intro k; rfl
  | cons a l ih => intro k; rw [forceM, seqNat_eq, seqNat_eq, ih]
theorem forceP_eq {β : Type} (l : List Prog) : ∀ k : List Prog → β, forceP l k = k l := by
  induction l with
  | nil => intro k; rfl
  | cons a l ih => intro k; rw [forceP, seqNat_eq, forceM_eq, forceM_eq, ih]
theorem forceT_eq {β : Type} (t : Turn) (k : Turn → β) : forceT t k = k t := by
  rw [forceT, forceP_eq, forceP_eq, forceL_eq, forceL_eq]

-- from here on nothing may unfold a packed vector into its 729 summands
attribute [irreducible] pack push mask

/-- a function on the small quotient as 21 packed vectors -/
def enc (f : ℕ × ℕ → ℕ) : List ℕ := (List.range 21).map fun k => pack (fun c => f (k, c)) 729

theorem enc_congr {f g : ℕ × ℕ → ℕ} (h : ∀ k < 21, ∀ c < 729, f (k, c) = g (k, c)) : enc f = enc g :=
  List.map_congr_left fun k hk => pack_congr (h k (List.mem_range.1 hk))

theorem enc_get (f : ℕ × ℕ → ℕ) {k : ℕ} (hk : k < 21) : (enc f).getD k 0 = pack (fun c => f (k, c)) 729 := by
  unfold enc
  rw [List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_map, List.getElem_range]

theorem add2_eq (f g : ℕ × ℕ → ℕ) : add2 (enc f) (enc g) = enc fun x => f x + g x := by
  unfold add2 enc
  rw [List.zipWith_map, List.zipWith_self]
  exact List.map_congr_left fun k _ => pack_add _ _ _

theorem mul_eq (n : ℕ) (f : ℕ × ℕ → ℕ) : (enc f).map (Nat.mul n) = enc fun x => n * f x := by
  unfold enc
  rw [List.map_map]
  refine List.map_congr_left fun k _ => ?_
  rw [Function.comp_apply, pack_mul]

theorem mix_eq (n1 n2 n3 : ℕ) (f g h : ℕ × ℕ → ℕ) :
    mix n1 n2 n3 (enc f) (enc g) (enc h) = enc fun x => n1 * f x + (n2 * g x + n3 * h x) := by
  rw [mix, mul_eq, mul_eq, mul_eq, add2_eq, add2_eq]

theorem turnP_eq {l : List Move} (hl : ∀ m ∈ l, m.Ok) {s : ℕ → ℕ} (hs : ∀ k < 21, s k < 21) {f : ℕ × ℕ → ℕ}
    (hf : ∀ x, f x < 2 ^ 160) :
    turnP (l.map Move.prog) ((List.range 21).map s) (enc f) = enc fun x => f (s x.1, pull l x.2) := by
  rw [turnP, List.map_map]
  refine List.map_congr_left fun k hk => ?_
  show runP _ ((enc f).getD (s k) 0) = _
  rw [enc_get f (hs k (List.mem_range.1 hk)), runP_eq l hl _ fun c _ => hf _]

theorem patTurn_list : ∀ a : Fin 3, patTurn a = (List.range 21).map fun k => (patTurn a).getD k 0 := by decide +kernel
theorem patTurn_list2 : ∀ a : Fin 3, ((patTurn a).map fun k => (patTurn a).getD k 0) =
    (List.range 21).map fun k => (patTurn a).getD ((patTurn a).getD k 0) 0 := by decide +kernel
theorem patTurn_lt : ∀ a : Fin 3, ∀ k : Fin 21, (patTurn a).getD k 0 < 21 := by decide +kernel

theorem quarter_eq (a : Fin 3) {f : ℕ × ℕ → ℕ} (hf : ∀ x, f x < 2 ^ 160) :
    turnP (turnData a).g1 (turnData a).s1 (enc f) = enc fun x => f (smallStep a x) := by
  show turnP ((quarter a).map Move.prog) (patTurn a) (enc f) = _
  rw [patTurn_list, turnP_eq (quarter_ok a) (fun k hk => patTurn_lt a ⟨k, hk⟩) hf]
  refine enc_congr fun k _ c hc => ?_
  rw [quarter_pull a ⟨c, hc⟩]; rfl

theorem half_eq (a : Fin 3) {f : ℕ × ℕ → ℕ} (hf : ∀ x, f x < 2 ^ 160) :
    turnP (turnData a).g2 (turnData a).s2 (enc f) = enc fun x => f (smallStep a (smallStep a x)) := by
  show turnP ((half a).map Move.prog) ((patTurn a).map fun k => (patTurn a).getD k 0) (enc f) = _
  rw [patTurn_list2, turnP_eq (half_ok a) (fun k hk => patTurn_lt a ⟨_, patTurn_lt a ⟨k, hk⟩⟩) hf]
  refine enc_congr fun k _ c hc => ?_
  rw [half_pull a ⟨c, hc⟩]; rfl

theorem ending_eq (a : Fin 3) {b1 b2 b3 : ℕ × ℕ → ℕ} (h1 : ∀ x, b1 x < 2 ^ 150) (h2 : ∀ x, b2 x < 2 ^ 150)
    (h3 : ∀ x, b3 x < 2 ^ 150) {β : Type} (k : List ℕ → β) :
    ending (turnData a) (enc b1) (enc b2) (enc b3) k = k (enc (lastSyll btm (smallStep a) b1 b2 b3)) := by
  simp only [ending, forceL_eq, mix_eq]
  have e : (2 : ℕ) ^ 160 = 1024 * 2 ^ 150 := by norm_num
  rw [quarter_eq a fun x => by have := h1 x; have := h2 x; have := h3 x; omega]
  simp only [add2_eq]
  rw [half_eq a fun x => by
    have := h1 x; have := h2 x; have := h1 (smallStep a x); have := h2 (smallStep a x); have := h3 (smallStep a x)
    omega]
  simp only [add2_eq]
  congr 1
  refine enc_congr fun k _ c _ => ?_
  rw [btm_lastSyll]; ring

/-- the counts of `PerCornerCover` on the small quotient: prefixes (shifted by 2), words by last axis, all words -/
def pre (n : ℕ) (a : Fin 3) : ℕ × ℕ → ℕ := prefixCount btm smallStep smallOne n a
def las (n : ℕ) (a : Fin 3) : ℕ × ℕ → ℕ := lastSyll btm (smallStep a) (pre (n + 2) a) (pre (n + 1) a) (pre n a)
def bal (n : ℕ) : ℕ × ℕ → ℕ := ballCount btm smallStep smallOne n

theorem pre_lt {n : ℕ} (hn : n ≤ 30) (a : Fin 3) (x : ℕ × ℕ) : pre n a x < 2 ^ 150 := by
  have h1 : 1600 * pre n a x ≤ 40 ^ n := prefix_bound smallOne_le n a x
  have h2 : 40 ^ n ≤ 40 ^ 30 := Nat.pow_le_pow_right (by norm_num) hn
  have h3 : 40 ^ 30 < 1600 * 2 ^ 150 := by norm_num
  omega
theorem bal_lt {n : ℕ} (hn : n ≤ 29) (x : ℕ × ℕ) : bal n x < 2 ^ 160 := by
  have h1 : 1600 * bal n x ≤ 62 * 40 ^ (n + 1) := ball_bound smallOne_le n x
  have h2 : 40 ^ (n + 1) ≤ 40 ^ 30 := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h3 : 62 * 40 ^ 30 < 1600 * 2 ^ 160 := by norm_num
  omega

theorem pre_succ (n : ℕ) (a : Fin 3) (x : ℕ × ℕ) : pre (n + 3) a x =
    match a with | 0 => las n 1 x + las n 2 x | 1 => las n 0 x + las n 2 x | 2 => las n 0 x + las n 1 x := by
  unfold pre
  rw [prefixCount_succ, filter_ne]
  fin_cases a <;> rfl
theorem bal_succ (n : ℕ) (x : ℕ × ℕ) : bal (n + 1) x = bal n x + (las n 0 x + (las n 1 x + las n 2 x)) := by
  have w : ∀ a, wordCount btm smallStep smallOne (n + 1) a x = las n a x := fun _ => rfl
  unfold bal ballCount
  rw [Finset.sum_range_succ _ (n + 1), Fin.sum_univ_three, w, w, w]
  ring

theorem loop_eq (m : ℕ) : ∀ n, n + m ≤ 29 → loop (turnData 0) (turnData 1) (turnData 2) m
    (enc (pre (n + 2) 0)) (enc (pre (n + 2) 1)) (enc (pre (n + 2) 2))
    (enc (pre (n + 1) 0)) (enc (pre (n + 1) 1)) (enc (pre (n + 1) 2))
    (enc (pre n 0)) (enc (pre n 1)) (enc (pre n 2)) (enc (bal n)) = enc (bal (n + m)) := by
  induction m with
  | zero => intro n _; rfl
  | succ m ih =>
    intro n hn
    have l1 : ∀ a x, pre (n + 2) a x < 2 ^ 150 := pre_lt (by omega)
    have l2 : ∀ a x, pre (n + 1) a x < 2 ^ 150 := pre_lt (by omega)
    have l3 : ∀ a x, pre n a x < 2 ^ 150 := pre_lt (by omega)
    have e : ∀ a, lastSyll btm (smallStep a) (pre (n + 2) a) (pre (n + 1) a) (pre n a) = las n a := fun _ => rfl
    have e0 : (fun x => las n 1 x + las n 2 x) = pre (n + 1 + 2) 0 := funext fun x => (pre_succ n 0 x).symm
    have e1 : (fun x => las n 0 x + las n 2 x) = pre (n + 1 + 2) 1 := funext fun x => (pre_succ n 1 x).symm
    have e2 : (fun x => las n 0 x + las n 1 x) = pre (n + 1 + 2) 2 := funext fun x => (pre_succ n 2 x).symm
    have e3 : (fun x => bal n x + (las n 0 x + (las n 1 x + las n 2 x))) = bal (n + 1) :=
      funext fun x => (bal_succ n x).symm
    rw [loop, ending_eq 0 (l1 0) (l2 0) (l3 0), ending_eq 1 (l1 1) (l2 1) (l3 1), ending_eq 2 (l1 2) (l2 2) (l3 2)]
    simp only [e, forceL_eq, add2_eq]
    rw [e0, e1, e2, e3, ih (n + 1) (by omega), show n + 1 + m = n + (m + 1) by omega]

theorem zeros_eq : zeros = enc fun _ => 0 := by
  have h : ∀ n, pack (fun _ => 0) n = 0 := fun n => by unfold pack; simp
  unfold enc
  simp only [h]
  rfl
theorem ones_eq : ones = enc smallOne := by
  have h : ∀ k, pack (fun c => smallOne (k, c)) 729 = if k = 0 then 1 else 0 := fun k => by
    unfold pack
    rw [Finset.sum_eq_single 0 (fun c _ hc => by simp [smallOne, hc])
      (fun h => absurd (Finset.mem_range.2 (by omega)) h)]
    by_cases hk : k = 0 <;> simp [smallOne, hk]
  unfold enc
  simp only [h]
  rfl

theorem balls_eq {d : ℕ} (hd : d ≤ 29) : balls d = enc (bal d) := by
  have h := loop_eq d 0 (by omega)
  have z0 : ∀ a, pre 0 a = fun _ => 0 := fun _ => rfl
  have z1 : ∀ a, pre (0 + 1) a = fun _ => 0 := fun _ => rfl
  have z2 : ∀ a, pre (0 + 2) a = smallOne := fun _ => rfl
  have z3 : bal 0 = smallOne := funext fun x => by simp [bal, ballCount, wordCount]
  rw [z0, z0, z0, z1, z1, z1, z2, z2, z2, z3, ← zeros_eq, ← ones_eq, zero_add] at h
  rw [balls, forceT_eq, forceT_eq, forceT_eq, h]

/-- **The packed computation is correct.** -/
theorem count_eq {d k c : ℕ} (hd : d ≤ 29) (hk : k < 21) (hc : c < 729) :
    count d k c = ballCount btm smallStep smallOne d (k, c) := by
  rw [count, balls_eq hd, enc_get _ hk]
  exact pack_get (f := fun c => bal d (k, c)) (fun c _ => bal_lt hd _) hc

/-! ## 7. The class with few words -/

/-- twist code of the class that is used; its pattern is number 3, which is `0 0 0 1 0 0 1` -/
def hardTwist : ℕ := 581
/-- shortest words (in the letters of `GodsNumber.Lower`) for the 240 corner states of the class -/
def smallWords : List (List ℕ) :=
  [[32, 80, 32, 96, 16, 144, 96, 48, 80, 176], [32, 144, 96, 48, 96, 48, 160, 112, 176],
   [16, 80, 144, 48, 160, 96, 16, 112, 16], [80, 176, 80, 16, 96, 16, 176, 80, 16],
   [16, 176, 16, 160, 80, 160, 80, 32, 176, 112], [16, 144, 96, 160, 80, 144, 32, 144, 32, 144],
   [16, 144, 80, 48, 144, 96, 144, 80, 48, 96], [176, 112, 16, 80, 160, 96, 48, 144, 112],
   [16, 144, 112, 144, 112, 16, 176, 112, 160], [48, 80, 144, 32, 176, 80, 160, 48, 144],
   [48, 144, 80, 16, 176, 112, 144, 32, 160], [16, 176, 32, 176, 96, 176, 112, 160, 32, 80],
   [32, 176, 112, 144, 112, 16, 144, 112, 160], [80, 48, 176, 16, 80, 32, 176, 80, 16],
   [16, 112, 32, 112, 48, 112, 160, 16, 176, 16], [32, 160, 16, 112, 48, 144, 80, 16, 176],
   [48, 80, 160, 80, 32, 144, 80, 160, 96, 144], [144, 96, 160, 80, 176, 96, 176, 32, 144],
   [112, 16, 96, 48, 160, 48, 80, 48, 112], [16, 176, 32, 176, 96, 144, 32, 80, 160, 80],
   [80, 48, 112, 48, 96, 144, 80, 16, 96, 160], [32, 112, 48, 160, 16, 176, 96, 16, 176],
   [16, 160, 96, 48, 176, 80, 48, 144, 48, 144], [176, 32, 176, 96, 176, 112, 160, 32, 112],
   [144, 16, 176, 80, 160, 48, 144, 80, 48], [176, 96, 176, 32, 176, 16, 160, 32, 176],
   [16, 176, 112, 16, 80, 160, 96, 48, 144], [16, 112, 16, 96, 32, 80, 16, 160, 32, 112],
   [144, 96, 176, 32, 176, 16, 160, 32, 144], [16, 160, 16, 176, 112, 144, 112, 16, 176],
   [176, 32, 176, 96, 144, 32, 80, 160, 96], [16, 96, 48, 144, 32, 96, 176, 96, 144, 32],
   [176, 80, 32, 176, 80, 160, 112, 48, 96], [16, 144, 112, 160, 16, 176, 96, 144, 16],
   [16, 144, 96, 144, 32, 144, 80, 160, 32], [144, 96, 144, 32, 144, 80, 160, 32, 96],
   [32, 176, 16, 160, 80, 160, 80, 32, 176], [32, 96, 16, 112, 32, 112, 160, 48, 112, 144],
   [32, 144, 48, 80, 144, 48, 144, 112, 144, 32], [32, 176, 32, 176, 96, 144, 32, 80, 160, 112],
   [80, 16, 176, 80, 176, 48, 144, 80, 32], [144, 96, 160, 112, 176, 96, 176, 32, 176],
   [48, 112, 16, 96, 48, 160, 48, 80, 48], [16, 80, 144, 16, 160, 112, 16, 112, 16, 160],
   [160, 32, 176, 112, 144, 112, 16, 144, 112], [112, 16, 144, 112, 160, 16, 176, 80, 144],
   [32, 96, 48, 144, 96, 144, 32, 176, 32], [80, 16, 160, 96, 48, 80, 48, 144, 48],
   [32, 80, 160, 80, 32, 144, 80, 160, 96, 144], [16, 160, 16, 144, 96, 176, 32, 144, 32, 176],
   [160, 16, 112, 48, 144, 80, 16, 176, 80], [176, 32, 176, 96, 144, 32, 80, 160, 80],
   [16, 176, 112, 144, 112, 16, 144, 112, 160], [48, 80, 48, 176, 16, 80, 32, 176, 80, 16],
   [112, 32, 112, 48, 112, 160, 16, 176, 16], [16, 160, 16, 112, 48, 144, 80, 16, 176],
   [16, 112, 48, 160, 16, 176, 96, 16, 176], [80, 144, 80, 48, 144, 48, 144, 96, 160, 16],
   [96, 48, 96, 144, 96, 144, 32, 176, 32], [160, 96, 48, 176, 80, 48, 144, 48, 144],
   [32, 112, 48, 144, 96, 144, 80, 176, 16, 176], [160, 16, 176, 112, 144, 112, 16, 176],
   [144, 96, 48, 144, 48, 112, 48, 80, 32], [96, 48, 144, 32, 96, 176, 96, 144, 32],
   [96, 48, 160, 80, 48, 144, 80, 16, 176], [16, 144, 96, 144, 96, 144, 16, 160, 32, 144],
   [176, 112, 16, 80, 160, 96, 48, 144], [112, 16, 96, 32, 80, 16, 160, 32, 112],
   [144, 112, 160, 16, 176, 96, 144, 16], [80, 144, 32, 176, 80, 160, 48, 144, 112],
   [16, 176, 32, 176, 96, 176, 112, 160, 32, 96], [144, 96, 144, 32, 144, 80, 160, 32],
   [16, 80, 32, 96, 16, 144, 96, 48, 80, 176], [16, 144, 96, 48, 96, 48, 160, 112, 176],
   [80, 144, 48, 160, 96, 16, 112, 16], [176, 80, 16, 112, 16, 176, 80, 176, 80],
   [176, 16, 160, 80, 160, 80, 32, 176, 112], [144, 96, 160, 80, 144, 32, 144, 32, 144],
   [144, 80, 48, 144, 96, 144, 80, 48, 96], [48, 176, 112, 16, 80, 160, 96, 48, 144, 112],
   [144, 112, 144, 112, 16, 176, 112, 160], [32, 80, 144, 32, 176, 80, 160, 48, 144],
   [32, 144, 80, 16, 176, 112, 144, 32, 160], [176, 32, 176, 96, 176, 112, 160, 32, 80],
   [16, 160, 48, 144, 96, 176, 32, 144, 32, 144], [32, 144, 32, 160, 16, 144, 96, 16, 160, 16],
   [80, 144, 16, 160, 112, 16, 112, 16, 160], [32, 112, 16, 96, 48, 160, 48, 80, 48],
   [176, 96, 176, 32, 144, 32, 176, 112, 160], [80, 176, 48, 176, 32, 80, 176, 80, 16],
   [16, 80, 144, 48, 160, 96, 16, 112, 16, 80], [16, 96, 48, 144, 96, 144, 32, 176, 32],
   [16, 176, 16, 160, 80, 160, 80, 32, 176], [16, 96, 16, 112, 32, 112, 160, 48, 112, 144],
   [16, 144, 48, 80, 144, 48, 144, 112, 144, 32], [16, 176, 32, 176, 96, 144, 32, 80, 160, 112],
   [144, 96, 48, 96, 48, 160, 112, 176, 80], [160, 48, 176, 96, 144, 96, 176, 32, 176],
   [32, 144, 80, 48, 144, 96, 144, 80, 48, 96], [16, 176, 112, 16, 80, 160, 96, 48, 144, 112],
   [176, 80, 16, 144, 112, 16, 160, 112, 32], [48, 144, 96, 48, 96, 48, 160, 112, 176],
   [112, 16, 96, 32, 80, 16, 160, 32], [16, 80, 176, 80, 16, 96, 16, 176, 80, 16],
   [80, 144, 32, 176, 80, 160, 48, 144], [160, 48, 176, 80, 48, 144, 48, 144],
   [144, 96, 144, 32, 144, 80, 160, 32, 80], [144, 80, 16, 176, 112, 144, 32, 160],
   [16, 144, 16, 176, 80, 160, 48, 144, 80, 48], [16, 176, 96, 176, 32, 176, 16, 160, 32, 176],
   [32, 176, 112, 16, 80, 160, 96, 48, 144], [80, 16, 96, 32, 80, 16, 112, 160, 32],
   [112, 48, 144, 96, 144, 80, 176, 16, 176], [160, 48, 144, 80, 48, 144, 48, 176],
   [160, 16, 160, 112, 48, 144, 80, 16, 176], [32, 96, 48, 144, 32, 96, 176, 96, 144, 32],
   [144, 96, 176, 32, 144, 32, 144, 112, 160], [176, 80, 32, 176, 80, 160, 112, 48],
   [176, 32, 176, 96, 176, 112, 160, 32], [16, 144, 96, 144, 32, 144, 80, 160, 32, 96],
   [144, 80, 48, 144, 48, 176, 96, 160], [16, 80, 48, 176, 16, 80, 32, 176, 80, 16],
   [96, 48, 144, 96, 144, 32, 176, 32, 112], [48, 160, 16, 112, 48, 144, 80, 16, 176],
   [80, 160, 80, 32, 144, 80, 160, 96, 144], [112, 160, 48, 112, 144, 96, 48, 80, 32],
   [112, 160, 32, 176, 96, 16, 96, 48, 160], [32, 176, 32, 176, 96, 144, 32, 80, 160, 80],
   [80, 48, 176, 96, 16, 144, 96, 176, 80, 176], [48, 112, 48, 160, 16, 176, 96, 16, 176],
   [144, 112, 16, 112, 16, 144, 96, 32, 176], [16, 176, 32, 176, 96, 176, 112, 160, 32, 112],
   [160, 48, 112, 144, 48, 96, 16, 112, 16], [48, 176, 16, 160, 80, 160, 80, 32, 176],
   [48, 176, 32, 176, 96, 144, 32, 80, 160, 112], [80, 32, 176, 16, 96, 32, 112, 160, 48],
   [16, 160, 32, 176, 112, 144, 112, 16, 144, 112], [144, 96, 144, 96, 176, 32, 144, 112, 160],
   [48, 96, 48, 144, 96, 144, 32, 176, 32], [16, 80, 16, 160, 96, 48, 80, 48, 144, 48],
   [144, 32, 160, 16, 144, 96, 16, 160, 16], [96, 48, 144, 96, 48, 80, 176, 96, 48],
   [112, 16, 96, 48, 160, 48, 80, 48], [176, 112, 16, 80, 160, 96, 48, 144, 80],
   [16, 112, 48, 144, 96, 144, 80, 176, 16, 176], [16, 160, 48, 144, 80, 48, 144, 48, 176],
   [16, 160, 16, 160, 112, 48, 144, 80, 16, 176], [144, 80, 32, 80, 176, 80, 176, 96, 16],
   [32, 144, 16, 176, 80, 160, 48, 144, 80, 48], [144, 96, 144, 96, 144, 16, 160, 32, 144],
   [48, 176, 112, 16, 80, 160, 96, 48, 144], [16, 80, 16, 96, 32, 80, 16, 112, 160, 32],
   [16, 176, 80, 32, 176, 80, 160, 112, 48], [144, 112, 160, 16, 176, 96, 144, 16, 96],
   [176, 32, 176, 96, 176, 112, 160, 32, 96], [16, 176, 32, 176, 96, 176, 112, 160, 32],
   [16, 80, 160, 80, 32, 144, 80, 160, 96, 144], [160, 16, 144, 96, 176, 32, 144, 32, 176],
   [160, 48, 80, 144, 32, 176, 80, 48, 176], [48, 176, 32, 176, 96, 144, 32, 80, 160, 80],
   [176, 112, 144, 112, 16, 144, 112, 160], [32, 80, 48, 176, 16, 80, 32, 176, 80, 16],
   [144, 96, 160, 80, 176, 96, 16, 80, 176], [160, 16, 112, 48, 144, 80, 16, 176],
   [112, 48, 160, 16, 176, 96, 16, 176], [80, 48, 112, 48, 96, 144, 112, 160, 96, 48],
   [144, 96, 144, 32, 144, 80, 160, 32, 112], [16, 144, 112, 16, 112, 16, 144, 96, 32, 176],
   [176, 32, 80, 176, 16, 176, 48, 80, 32], [16, 160, 48, 176, 96, 144, 96, 176, 32, 176],
   [176, 80, 16, 112, 16, 176, 80, 176, 96], [32, 176, 112, 16, 80, 160, 96, 48, 144, 112],
   [80, 32, 96, 16, 144, 96, 48, 80, 176], [144, 96, 48, 96, 48, 160, 112, 176],
   [16, 112, 16, 96, 32, 80, 16, 160, 32], [32, 80, 176, 80, 16, 96, 16, 176, 80, 16],
   [16, 80, 144, 32, 176, 80, 160, 48, 144], [16, 160, 48, 176, 80, 48, 144, 48, 144],
   [96, 16, 96, 176, 32, 176, 96, 144, 32], [16, 144, 80, 16, 176, 112, 144, 32, 160],
   [96, 160, 48, 144, 96, 144, 32, 176, 32], [144, 80, 48, 144, 48, 144, 96, 160, 112],
   [80, 144, 48, 160, 96, 16, 112, 16, 80], [96, 48, 144, 96, 144, 32, 176, 32],
   [160, 48, 144, 96, 176, 32, 144, 32, 144], [16, 144, 32, 160, 16, 144, 96, 16, 160, 16],
   [16, 176, 112, 16, 80, 160, 96, 48, 144, 80], [16, 112, 16, 96, 48, 160, 48, 80, 48],
   [96, 16, 112, 32, 112, 160, 48, 112, 144], [176, 16, 160, 80, 160, 80, 32, 176],
   [176, 32, 176, 96, 144, 32, 80, 160, 112], [144, 48, 80, 144, 48, 144, 112, 144, 32],
   [80, 32, 96, 16, 144, 96, 48, 80, 176, 96], [80, 48, 176, 16, 80, 32, 176, 80, 16, 112],
   [16, 112, 16, 96, 32, 80, 16, 160, 32, 96], [112, 160, 32, 144, 96, 48, 160, 16, 160],
   [176, 80, 48, 144, 48, 176, 80, 160], [176, 16, 160, 80, 160, 80, 32, 176, 80],
   [144, 48, 112, 144, 112, 144, 96, 176, 48], [144, 80, 48, 144, 96, 144, 80, 48],
   [16, 176, 96, 144, 96, 176, 32, 144, 80, 160], [48, 96, 176, 96, 144, 32, 144, 112, 160, 32],
   [16, 176, 32, 176, 96, 144, 32, 80, 160], [176, 112, 16, 80, 160, 96, 48, 144, 96],
   [16, 144, 96, 48, 96, 48, 160, 112, 176, 112], [144, 80, 48, 144, 48, 144, 96, 160],
   [176, 80, 16, 112, 16, 176, 80, 176], [96, 48, 144, 96, 144, 32, 176, 32, 80],
   [32, 96, 176, 96, 144, 32, 144, 112, 160, 32], [176, 96, 144, 96, 176, 32, 144, 80, 160],
   [16, 80, 144, 32, 160, 96, 144, 48, 160, 32], [176, 32, 176, 96, 144, 32, 80, 160],
   [96, 32, 112, 144, 96, 16, 96, 48, 80, 160], [96, 144, 32, 160, 80, 176, 48, 96, 144, 16],
   [112, 16, 96, 32, 80, 16, 160, 32, 96], [112, 16, 96, 48, 160, 48, 80, 48, 80],
   [96, 176, 80, 32, 176, 48, 80, 32, 176, 32], [80, 16, 96, 16, 160, 32, 112, 16, 144, 16],
   [112, 16, 144, 80, 48, 160, 96, 144, 48], [80, 144, 48, 160, 96, 16, 112, 16, 96],
   [80, 48, 80, 32, 112, 144, 48, 112, 160], [96, 176, 96, 144, 32, 144, 112, 160, 32],
   [32, 176, 32, 176, 96, 144, 32, 80, 160], [16, 176, 112, 16, 80, 160, 96, 48, 144, 96],
   [160, 32, 176, 112, 144, 112, 16, 144], [96, 16, 112, 176, 80, 176, 16, 96, 176],
   [16, 144, 48, 112, 144, 112, 144, 96, 176, 48], [16, 144, 80, 48, 144, 96, 144, 80, 48],
   [16, 96, 176, 96, 144, 32, 144, 112, 160, 32], [176, 16, 96, 176, 32, 144, 32, 112, 176],
   [80, 144, 32, 160, 96, 144, 48, 160, 32], [48, 176, 32, 176, 96, 144, 32, 80, 160],
   [144, 96, 48, 96, 48, 160, 112, 176, 112], [16, 160, 32, 176, 112, 144, 112, 16, 144],
   [32, 144, 80, 48, 144, 96, 144, 80, 48], [160, 48, 144, 96, 48, 80, 144, 96, 16],
   [80, 16, 176, 80, 176, 48, 144, 80, 32, 80], [112, 32, 80, 16, 96, 32, 160, 48, 144, 16],
   [144, 48, 112, 176, 80, 176, 80, 16, 160], [112, 160, 32, 80, 16, 96, 32, 176, 16]]

/-- the corner state of a word as a number: the images of the seven reference stickers in base 24 -/
def stateNum (ws : List ℕ) : ℕ := (List.range 7).foldl (fun n j => 24 * n + evalN ws 0 (refS j)) 0

/-- the five patterns of `PerCornerCover` that are merged into pattern 3 -/
theorem hard_patterns : ∀ k ∈ [6, 8, 15, 33, 63], k < 105 ∧ merge.getD k 0 = 3 := by decide
theorem smallWords_ok : ∀ ws ∈ smallWords, (∀ n ∈ ws, n < 192) ∧ ∃ k ∈ [6, 8, 15, 33, 63], ∀ j : Fin 7,
    stickerLab (evalN ws 0 (refS j)) = 3 * (pattern k).getD j 0 + (twistDecode hardTwist).getD j 0 := by
  decide +kernel
theorem smallWords_length : smallWords.length = 240 := by decide +kernel
theorem smallWords_nodup : (smallWords.map stateNum).Nodup := by decide +kernel

theorem word_inSmall {ws} (h : ws ∈ smallWords) : InSmall (3, hardTwist) (word ws 0) := by
  obtain ⟨h1, k, hk, h2⟩ := smallWords_ok ws h
  obtain ⟨h3, h4⟩ := hard_patterns k hk
  have e1 : (k * 729 + hardTwist) / 729 = k := by unfold hardTwist; omega
  have e2 : (k * 729 + hardTwist) % 729 = hardTwist := by unfold hardTwist; omega
  refine ⟨⟨k * 729 + hardTwist, by unfold NQ hardTwist; omega⟩, ⟨fun i => G_tw (word_mem ws) i, fun j => ?_⟩, ?_⟩
  · rw [word_apply ws h1]
    simp only [e1, e2]
    exact h2 j
  · simp only [e1, e2, h4]

theorem smallStates_nodup : (smallWords.map fun ws => word ws 0).Nodup := by
  refine List.Nodup.of_map
    (fun σ : Perm (Fin 24) => (List.range 7).foldl (fun n j => 24 * n + (σ (refS j)).val) 0) ?_
  rw [List.map_map]
  convert smallWords_nodup using 1
  refine List.map_congr_left fun ws h => ?_
  simp only [Function.comp, stateNum, word_apply ws (smallWords_ok ws h).1]
  rfl

open Classical in
/-- `few_words` for the small quotient: if the class total is small, one of its 240 corner states has few words -/
theorem few_words_small (d : ℕ)
    (h : 24 ^ 6 * ballCount btm smallStep smallOne d (3, hardTwist) < 240 * (24).factorial ^ 2) :
    ∃ σ : Perm (Fin 24), ∃ g ∈ G, (∀ i, g 0 i = σ i) ∧
      24 ^ 6 * perCornerBallBound btm d σ < (24).factorial ^ 2 := by
  by_contra hc
  push Not at hc
  let A := (smallWords.map fun ws => word ws 0).toFinset
  have hA : A.card = 240 := by
    rw [List.toFinset_card_of_nodup smallStates_nodup, List.length_map, smallWords_length]
  have mem : ∀ σ ∈ A, ∃ ws ∈ smallWords, word ws 0 = σ := fun σ hσ => by
    simpa [A] using hσ
  have h1 : ∑ σ ∈ A, perCornerBallBound btm d σ ≤ ballCount btm smallStep smallOne d (3, hardTwist) := by
    refine sum_ball InSmall.step InSmall.one d (3, hardTwist) A fun σ hσ => ?_
    obtain ⟨ws, hw, rfl⟩ := mem σ hσ
    exact word_inSmall hw
  have h2 : A.card • (24).factorial ^ 2 ≤ ∑ σ ∈ A, 24 ^ 6 * perCornerBallBound btm d σ :=
    Finset.card_nsmul_le_sum _ _ _ fun σ hσ => by
      obtain ⟨ws, -, rfl⟩ := mem σ hσ
      exact hc _ _ (word_mem ws) fun _ => rfl
  rw [hA, smul_eq_mul, ← Finset.mul_sum] at h2
  exact absurd (h2.trans (Nat.mul_le_mul_left _ h1)) (not_le.2 h)

/-! ## 8. The number and the theorem -/

/-- **The large computation**, done by the kernel: 29 steps of the recurrence on all 15309 classes -/
theorem packed_count : count 29 3 hardTwist = 461030735735972222427378166911398018390542 := by decide +kernel

/-- ratio 0.9536 -/
theorem btm_count_kernel :
    24 ^ 6 * ballCount btm smallStep smallOne 29 (3, hardTwist) < 240 * (24).factorial ^ 2 := by
  rw [← count_eq (by decide) (by decide) (by decide), packed_count]
  decide +kernel

end Packed

/-- Some 4x4x4 position cannot be solved in fewer than 30 moves (block turns: any contiguous block of layers).
This is `gods_number_btm_30` without `native_decide`. -/
theorem gods_number_btm_30_kernel : ∃ s, Reachable s ∧ ∀ sol : List Block, (∀ b ∈ sol, b.lo ≤ b.hi) →
    Solved (applyAll sol s) → 30 ≤ sol.length := by
  obtain ⟨s, h1, h2⟩ := lower_bound_perCorner btm 29 (Packed.few_words_small 29 Packed.btm_count_kernel)
  exact ⟨s, h1, fun sol ok hs => h2 sol (fun b hb => decide_eq_true (ok b hb)) hs⟩

end Cube4

#print axioms Cube4.Packed.count_eq
#print axioms Cube4.gods_number_btm_30_kernel
