import Mathlib

namespace KitLineage

-- Mask of a two-edge path through an ordinary column. The two
-- rows start alike. A disagreement and opposed latches give one
-- path direction. There are six neutral triples and two singletons.
def wedge (d x y : Bool) : ℕ :=
  if d && (x ^^ y) then (if x then 1 else 2) else 0

theorem wedge_counts :
    (∑ t ∈ (Finset.univ : Finset (Bool × Bool × Bool)),
       if wedge t.1 t.2.1 t.2.2 = 0 then 1 else 0 : ℕ) = 6 ∧
    (∑ t ∈ (Finset.univ : Finset (Bool × Bool × Bool)),
       if wedge t.1 t.2.1 t.2.2 = 1 then 1 else 0 : ℕ) = 1 ∧
    (∑ t ∈ (Finset.univ : Finset (Bool × Bool × Bool)),
       if wedge t.1 t.2.1 t.2.2 = 2 then 1 else 0 : ℕ) = 1 := by decide

-- Counts of words with no direction, a specified direction alone,
-- or both directions. The recurrences append a single column.
def words : ℕ → ℤ × ℤ × ℤ
  | 0 => (1,0,0)
  | n+1 =>
    let (e,s,f) := words n
    (6*e,e+7*s,2*s+8*f)

theorem word_count (n : ℕ) :
    words n = (6^n, 7^n-6^n, 8^n-2*7^n+6^n) := by
  induction n with
  | zero => norm_num [words]
  | succ n ih =>
    simp only [words, ih, pow_succ]
    exact Prod.ext (by dsimp; ring) (Prod.ext (by dsimp; ring) (by dsimp; ring))

-- Given a frozen entrant, the opposite site can settle at most its
-- one outstanding offer. Agreement already gave a first receipt.
theorem frozen_receipts (q : ℤ) (x : ℕ) :
    (if q = 0 then 1 else 0) + min (if q = 1 then 1 else 0)
      (x + if q = -1 then 1 else 0) ≤ 1 := by
  split_ifs <;> omega

theorem extra_receipt (q r : ℤ) (x : ℕ)
    (lower : 1 ≤ x ↔ q = 1 ∧ r = 1) :
    min (if q = 1 then 1 else 0) (x + if q = -1 then 1 else 0) =
    (if q = 1 ∧ r = 1 then 1 else 0) := by
  split_ifs <;> omega

-- b is the number of opposite sites including the exceptional column.
def jam (b : ℕ) : ℚ :=
  (1-2*(7/8:ℚ)^(b-1)+(3/4:ℚ)^(b-1))/2

theorem jam_words (n : ℕ) :
    (words n).2.2 = (2 * (8:ℚ)^n) * jam (n+1) := by
  rw [word_count]
  simp only [jam, Nat.add_sub_cancel, Int.cast_add, Int.cast_sub, Int.cast_pow,
    Int.cast_ofNat, Int.cast_mul]
  have a : (8:ℚ)^n * (7/8:ℚ)^n = 7^n := by rw [← mul_pow]; norm_num
  have b : (8:ℚ)^n * (3/4:ℚ)^n = 6^n := by rw [← mul_pow]; norm_num
  linarith

theorem jam_mono (b : ℕ) (hb : 1 ≤ b) : jam b ≤ jam (b+1) := by
  have h : (3/4:ℚ)^(b-1) ≤ (7/8:ℚ)^(b-1) :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) _
  unfold jam
  rw [Nat.add_sub_cancel, show (7/8:ℚ)^b = (7/8:ℚ)^(b-1)*(7/8:ℚ) from
      by rw [← pow_succ, Nat.sub_add_cancel hb],
      show (3/4:ℚ)^b = (3/4:ℚ)^(b-1)*(3/4:ℚ) from
      by rw [← pow_succ, Nat.sub_add_cancel hb]]
  linarith

-- Expected work in 1/32 units. On a jam each link loses five
-- visits except for a retained offer actually collected later.
def loss (b : ℕ) : ℚ :=
  (10*(b:ℚ) - 1/2)*jam b - ((b:ℚ)-1)/4*jam (b-1)
def ordinary (b : ℕ) : ℚ := 12*(b:ℚ)+2
def parent (b : ℕ) : ℚ := 14*(b:ℚ)-2
def child (b : ℕ) : ℚ := parent b - 32*loss b

theorem receipt_ledger (b : ℕ) :
    10*(b:ℚ)*jam b - 2*(jam b/4 + ((b:ℚ)-1)*jam (b-1)/8) = loss b := by
  unfold loss
  ring

theorem jam_floor (b : ℕ) (hb : 3 ≤ b) : 1/64 ≤ jam b := by
  induction b, hb using Nat.le_induction with
  | base => norm_num [jam]
  | succ b hb ih => exact ih.trans (jam_mono b (by omega))

theorem loss_floor (b : ℕ) (hb : 3 ≤ b) : 8*(b:ℚ)*jam b ≤ loss b := by
  have h : jam (b-1) ≤ jam b := by
    simpa [Nat.sub_add_cancel (show 1 ≤ b by omega)] using jam_mono (b-1) (by omega)
  have k : (3:ℚ) ≤ b := by exact_mod_cast hb
  have t : 0 ≤ jam b := le_trans (by norm_num) (jam_floor b hb)
  unfold loss
  nlinarith [mul_nonneg (sub_nonneg.mpr k) t,
    mul_nonneg (show 0 ≤ (b:ℚ)-1 by linarith) (sub_nonneg.mpr h)]

theorem reversal (b : ℕ) (hb : 3 ≤ b) :
    child b < ordinary b ∧ ordinary b < parent b := by
  have k : (3:ℚ) ≤ b := by exact_mod_cast hb
  have h := mul_le_mul_of_nonneg_left (jam_floor b hb) (show 0 ≤ (b:ℚ) by positivity)
  unfold child ordinary parent
  constructor <;> linarith [loss_floor b hb]

-- Odds of an ordinary donor against the exceptional donor in a square
-- population, after observing zero or one switch movements.
def odds (b : ℕ) (one : Bool) : ℚ :=
  ((b:ℚ)-1) * (if one then (b:ℚ)-1 else 1) * (3/4:ℚ)^(b-2)
def score (b : ℕ) (one : Bool) : ℚ := child b + odds b one * ordinary b

theorem small_threshold (b : ℕ) (lo : 3 ≤ b) (hi : b ≤ 13) :
    (if b ≤ 6 then 0 < score b false else score b false < 0) ∧
    (if b ≤ 12 then 0 < score b true else score b true < 0) := by
  interval_cases b <;> norm_num [score, odds, child, ordinary, parent, loss, jam]


-- One more donor on the same side is allowed in this envelope.
def limitOdds (b : ℕ) : ℚ := (b:ℚ)*((b:ℚ)-1)*(3/4:ℚ)^(b-2)

theorem odds_step (b : ℕ) (hb : 14 ≤ b) : limitOdds (b+1) ≤ limitOdds b := by
  unfold limitOdds
  rw [show b+1-2 = b-2+1 by omega, pow_succ]
  push_cast
  have k : (14:ℚ) ≤ b := by exact_mod_cast hb
  have h : ((b:ℚ)+1)*((b:ℚ)+1-1)*(3/4) ≤ (b:ℚ)*((b:ℚ)-1) := by
    nlinarith
  convert mul_le_mul_of_nonneg_right h (show 0 ≤ (3/4:ℚ)^(b-2) by positivity) using 1
  ring

theorem odds_bound (b : ℕ) (hb : 14 ≤ b) : limitOdds b ≤ 29/5 := by
  induction b, hb using Nat.le_induction with
  | base => norm_num [limitOdds]
  | succ b hb ih => exact (odds_step b hb).trans ih

theorem late_jam (b : ℕ) (hb : 14 ≤ b) : 1/3 ≤ jam b := by
  induction b, hb using Nat.le_induction with
  | base => norm_num [jam]
  | succ b hb ih => exact ih.trans (jam_mono b (by omega))

theorem late_reject (b : ℕ) (hb : 14 ≤ b) (u : ℚ) (hu : u ≤ limitOdds b) :
    child b + u * ordinary b < 0 := by
  have k : (14:ℚ) ≤ b := by exact_mod_cast hb
  have j := mul_le_mul_of_nonneg_left (late_jam b hb) (show 0 ≤ (b:ℚ) by positivity)
  have x := mul_le_mul_of_nonneg_right (hu.trans (odds_bound b hb))
    (show 0 ≤ 12*(b:ℚ)+2 by positivity)
  unfold child ordinary parent
  linarith [loss_floor b (by omega)]

theorem threshold (b : ℕ) (lo : 3 ≤ b) :
    (if b ≤ 6 then 0 < score b false else score b false < 0) ∧
    (if b ≤ 12 then 0 < score b true else score b true < 0) := by
  by_cases h : b ≤ 13
  · exact small_threshold b lo h
  have hb : 14 ≤ b := by omega
  have k : (14:ℚ) ≤ b := by exact_mod_cast hb
  have both (q : Bool) : score b q < 0 := by
    apply late_reject b hb
    unfold odds limitOdds
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    cases q <;> simp <;> nlinarith
  simpa only [ite_eq_right (show ¬ b ≤ 6 by omega), ite_eq_right (show ¬ b ≤ 12 by omega)]
    using And.intro (both false) (both true)

-- One-bit edit on an acceptance table, with the missing prior and
-- observation factor kept explicit. Both are positive on its support.
theorem edit_gain (base factor value : ℚ) (hf : 0 < factor) :
    (base < base + factor*value ↔ 0 < value) ∧
    (base + factor*value < base ↔ value < 0) := by
  constructor
  · simpa using (mul_pos_iff_of_pos_left hf : 0 < factor*value ↔ 0 < value)
  · simpa using (mul_pos_iff_of_pos_left hf : 0 < factor*(-value) ↔ 0 < -value)

-- Tickets are ordinary fuel units. No receipt is needed to revoke a
-- birth. Instead each realised receipt can activate a reserved slot.
theorem reserve (b paid visits : ℕ) (p : paid ≤ b) (v : visits ≤ 6*b) :
    0 ≤ 346*(b:ℤ) - 338*b - 8*paid + 64*visits ∧
    346*(b:ℤ) - 338*b - 8*paid + 64*visits ≤ 392*b := by omega

theorem local_copy (a b bank capacity : ℚ) (hc : 0 < capacity) :
    (bank+a)/(2*capacity) - (bank+b)/(2*capacity) = (a-b)/(2*capacity) ∧
    ((bank+b)/(2*capacity) < (bank+a)/(2*capacity) ↔ b < a) := by
  constructor
  · ring
  · rw [div_lt_div_iff_of_pos_right (show 0 < 2*capacity by positivity)]
    simp

-- A complete pilot that moves at least two different switches
-- cannot have copied the only one-paid-link role.
theorem certificate (pivot : Bool) (b moved : ℕ)
    (available : moved ≤ if pivot then 1 else b-1) (paid : 2 ≤ moved) :
    pivot = false := by
  cases pivot <;> simp_all
  omega

-- Probability of fewer than two marks among n independent paid gates.
def miss (n : ℕ) : ℚ := (3/4:ℚ)^n + (n:ℚ)/4*(3/4:ℚ)^(n-1)

theorem miss_step (n : ℕ) (hn : 1 ≤ n) : miss (n+1) ≤ miss n := by
  unfold miss
  rw [Nat.add_sub_cancel, pow_succ, show (3/4:ℚ)^n = (3/4:ℚ)^(n-1)*(3/4:ℚ)
    from by rw [← pow_succ, Nat.sub_add_cancel hn]]
  push_cast
  have k : 0 ≤ (n:ℚ)*(3/4:ℚ)^(n-1) := by positivity
  linarith

theorem miss_bound (n : ℕ) (hn : 12 ≤ n) : miss n ≤ 3/16 := by
  induction n, hn using Nat.le_induction with
  | base => norm_num [miss]
  | succ n hn ih => exact (miss_step n (by omega)).trans ih

theorem recruitment (a b : ℕ) (ha : 13 ≤ a) (hb : 13 ≤ b) :
    3/4 ≤ (((a:ℚ)-1)/a)*(1-miss (b-1)) := by
  have k : (13:ℚ) ≤ a := by exact_mod_cast ha
  have r : (12:ℚ)/13 ≤ ((a:ℚ)-1)/a := by
    rw [le_div_iff₀ (by linarith : (0:ℚ) < a)]
    linarith
  have m : (13:ℚ)/16 ≤ 1-miss (b-1) := by
    linarith [miss_bound (b-1) (by omega)]
  exact le_trans (by norm_num : (3:ℚ)/4 ≤ 12/13*(13/16))
    (mul_le_mul r m (by norm_num) (by linarith))

-- Relative fixation under symmetric one-entry proposals, with
-- N+1 policy carriers. The two directions have the same denominator.
def normalizer (x y : ℚ) (n : ℕ) : ℚ :=
  ∑ i ∈ Finset.range (n+1), x^i*y^(n-i)

theorem normalizer_swap (x y : ℚ) (n : ℕ) :
    normalizer x y n = normalizer y x n := by
  unfold normalizer
  rw [← Finset.sum_range_reflect]
  apply Finset.sum_congr rfl
  intro i hi
  have t := Finset.mem_range.mp hi
  rw [show n+1-1-i = n-i by omega, show n-(n-i) = i by omega, mul_comm]

def fix (resident mutant : ℚ) (n : ℕ) : ℚ :=
  mutant^n / normalizer resident mutant n

theorem detailed_balance (x y : ℚ) (n : ℕ) :
    x^n * fix x y n = y^n * fix y x n := by
  unfold fix
  rw [normalizer_swap x y]
  ring

-- The two tables in a pair differ on a single entry. If changing
-- the wrong entry adds d tickets and V is the overall best score,
-- bound the conditional probability of keeping the error.
theorem pair_bound (v d V : ℚ) (n : ℕ) (hv : 0 < v) (hd : 0 < d)
    (hi : v+d ≤ V) :
    v^n/(v^n+(v+d)^n) ≤ (V-d)^n/((V-d)^n+V^n) := by
  have h : 0 < V-d := by linarith
  have hp : 0 < V := by linarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have e : v*V ≤ (V-d)*(v+d) := by nlinarith
  have t := pow_le_pow_left₀ (by positivity) e n
  rw [mul_pow, mul_pow] at t
  linarith

-- A sender sees local spending. A separate receiver sees one bit.
-- Every code has an equally productive relabelling with the same
-- realised actions. The address table to be copied remains separate.
def flipDecoder (d : Bool → Bool) (x : Bool) := d (!x)

theorem mirror (d : Bool → Bool) (x : Bool) :
    flipDecoder d (!x) = d x := by simp [flipDecoder]

theorem decoder_types (d : Bool → Bool) :
    (∀ x, d x = d false) ∨ (∀ x, d x = x) ∨ (∀ x, d x = !x) := by
  cases a : d false <;> cases b : d true
  · left; intro x; cases x <;> simp [a,b]
  · right; left; intro x; cases x <;> assumption
  · right; right; intro x; cases x <;> assumption
  · left; intro x; cases x <;> simp [a,b]

theorem crossed (d : Bool → Bool) (h : d false ≠ d true) (x : Bool) :
    flipDecoder d x = !(d x) := by
  cases x <;> cases a : d false <;> cases b : d true <;> simp_all [flipDecoder]

-- The work sacrificed by an uninformative decoder at thirteen
-- partners. Margins are per opportunity in the original work units.
def w13 : ℚ := ordinary 13 * (12/13) * (1 - miss 12) / 32
def blind13 : ℚ := (12 * ordinary 13 + child 13) / (32*13)

theorem signal_margin :
    0 < blind13 ∧ 19/10 < w13-blind13 ∧ w13-blind13 < 2 := by
  norm_num [w13, blind13, ordinary, child, parent, loss, jam, miss]

-- In a stationary population of complementary encodings, the mean
-- action after independent pairing is constant across all inputs,
-- even when some decoders ignore the signal.
theorem independent_pair (p t f : ℚ) :
    p*(t/2+f/2) + (1-p)*(f/2+t/2) = (t+f)/2 := by ring

end KitLineage
