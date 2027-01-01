import Mathlib

/-! Algebra used in KIT_SPREAD.md. The transfer model, stochastic
reduction, path counting and preparation conditions are written arguments. -/
namespace KitSpread

theorem port_balance (a b : ℚ) :
    ((a+b)/2)^2 + ((a-b)/2)^2 = (a^2+b^2)/2 := by ring

theorem port_inverse (a b : ℚ) :
    (a+b)/2 + (a-b)/2 = a ∧ (a+b)/2 - (a-b)/2 = b := by
  constructor <;> ring

/-- Any lossless two-mode rotation sending the equal pair to a single
bin leaves half the original power there after a split. -/
theorem refocused {a r : ℝ} (h : r^2 = 2) :
    (r*(a/2))^2 = a^2/2 := by rw [mul_pow,h]; ring

def power : ℕ → ℚ
  | 0 => 1
  | k+1 => power k * (2*(k:ℚ)+1)/(2*(k:ℚ)+2)

theorem central (k : ℕ) : power k = (k.centralBinom : ℚ) / 4^k := by
  induction k with
  | zero => norm_num [power, Nat.centralBinom]
  | succ k ih =>
    have h : ((k:ℚ)+1) * ((k+1).centralBinom:ℚ) =
        2 * (2*(k:ℚ)+1) * (k.centralBinom:ℚ) := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ k
    rw [power, ih, pow_succ]
    have hn : 0 < 2*(k:ℚ)+2 := by positivity
    field_simp
    nlinarith only [h]

theorem profile (k : ℕ) :
    (∑ j ∈ Finset.range (k+1), ((k.choose j:ℚ)/2^k)^2) = power k := by
  simp_rw [div_pow, show ((2:ℚ)^k)^2 = 4^k by rw [← pow_mul, mul_comm k 2, pow_mul]; norm_num]
  rw [← Finset.sum_div, central]
  have h : (∑ j ∈ Finset.range (k+1), (k.choose j:ℚ)^2) = (k.centralBinom:ℚ) := by
    exact_mod_cast Nat.sum_range_choose_sq k
  rw [h]

theorem power_pos (k : ℕ) : 0 < power k := by
  induction k with
  | zero => norm_num [power]
  | succ k ih => rw [power]; positivity

theorem radiation (k : ℕ) :
    power k - power (k+1) = power k / (2*(k:ℚ)+2) := by
  rw [power]
  have h : 0 < 2*(k:ℚ)+2 := by positivity
  field_simp
  ring

theorem decreases (k : ℕ) : power (k+1) < power k :=
  sub_pos.mp (by rw [radiation]; have := power_pos k; positivity)

theorem sandwich (k : ℕ) :
    1 ≤ (4*(k:ℚ)+1) * (power k)^2 ∧ ((k:ℚ)+1) * (power k)^2 ≤ 1 := by
  induction k with
  | zero => norm_num [power]
  | succ k ih =>
    rw [power]
    push_cast
    have h : 0 < 2*(k:ℚ)+2 := by positivity
    obtain ⟨l,u⟩ := ih
    constructor
    · field_simp
      nlinarith only [mul_le_mul_of_nonneg_left l (sq_nonneg (2*(k:ℚ)+2)),
        sq_nonneg (power k)]
    · field_simp
      nlinarith only [mul_le_mul_of_nonneg_left u (sq_nonneg (2*(k:ℚ)+2)),
        show 0 ≤ (3*(k:ℚ)+2)*(power k)^2 by positivity]

/-- Given sufficient power after k visits, the squared launch ratio
is at least k+1. Here k counts mismatches at one seam. -/
theorem needed {k : ℕ} {b : ℚ} (ok : 1 ≤ b * power k) :
    (k:ℚ)+1 ≤ b^2 := by
  calc
    _ ≤ ((k:ℚ)+1) * (b * power k)^2 :=
      le_mul_of_one_le_right (by positivity) (one_le_pow₀ ok)
    _ = b^2 * (((k:ℚ)+1) * power k ^ 2) := by ring
    _ ≤ _ := mul_le_of_le_one_right (sq_nonneg _) (sandwich k).2

theorem sufficient {k : ℕ} {b : ℚ} (hb : 0 ≤ b)
    (fuel : 4*(k:ℚ)+1 ≤ b^2) : 1 ≤ b * power k := by
  have h := (sandwich k).1.trans (mul_le_mul_of_nonneg_right fuel (sq_nonneg (power k)))
  rw [← mul_pow] at h
  have hp := mul_nonneg hb (power_pos k).le
  nlinarith

/-- Each excursion escapes from the central seam with chance 1/x.
Union bound for the resulting geometric tail. -/
theorem centre_bound {p : ℚ} (hi : p ≤ 1) (k : ℕ) :
    1 - (1-p)^k ≤ (k:ℚ)*p := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr hi),
      show 0 ≤ (k:ℚ)*p^2 by positivity]

/-- D counts downward crossings in the reflected walk. -/
theorem local_time {below above offset a : ℕ} (l : below ≤ a)
    (r : above ≤ a) (h : offset ≤ 1) : below+above+offset ≤ 2*a+1 := by omega

/-- At each descending edge, the expected retained count plus the
threshold times the probability already stopped grows by at most the
immigration bound. The conditional mean estimate is supplied. -/
theorem stop_step {alive next crossed lost old a budget inc : ℚ}
    (past : alive + a*old ≤ budget)
    (mass : next + lost ≤ alive + inc)
    (cut : a*crossed ≤ lost) :
    next + a*(old+crossed) ≤ budget+inc := by linarith

theorem stop_sum (v fee : ℕ → ℚ) (initial : v 0 = 0)
    (step : ∀ i, v (i+1) ≤ v i + fee i) (n : ℕ) :
    v n ≤ ∑ i ∈ Finset.range n, fee i := by
  induction n with
  | zero => simp [initial]
  | succ n ih =>
    rw [Finset.sum_range_succ]
    exact (step n).trans (add_le_add_left ih _)

theorem half_bound {a p v : ℚ} (ha : 0 < a) (cut : a*p ≤ v)
    (endpt : v ≤ a/2) : 1/2 ≤ 1-p := by
  have h : p ≤ 1/2 := (mul_le_mul_iff_right₀ ha).mp (by linarith)
  linarith

/-- Equal-sized clonal and mixed groups. Three adaptive shares per
rigid share. Compare their total expected offspring per parent. -/
theorem spread {base gain cost p : ℚ} :
    3*base < 2*(base-cost+gain*p) + (base-cost) ↔ 3*cost < 2*gain*p := by
  constructor <;> intro h <;> linarith

theorem against_tie {gain p : ℚ} (hg : 0 < gain) :
    3*(gain/3) < 2*gain*p ↔ 1/2 < p := by
  rw [show 3*(gain/3) = 2*gain*(1/2) by ring]
  exact mul_lt_mul_iff_right₀ (by positivity)

/-- Transmission through every seam of the path forces a single
convention. Each seam also has to retain its own power. -/
theorem open_path (n : ℕ) (label : ℕ → Bool) (live : ℕ → Prop) :
    (∀ i < n, live i ∧ label i = label (i+1)) ↔
      (∀ i < n, live i) ∧ (∀ j ≤ n, label j = label 0) := by
  constructor
  · intro h
    refine ⟨fun i hi => (h i hi).1, ?_⟩
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro hj
      exact (h j (by omega)).2.symm.trans (ih (by omega))
  · rintro ⟨h,l⟩ i hi
    exact ⟨h i hi, (l i hi.le).trans (l (i+1) hi).symm⟩

/-- Per-seam loss in the refocused control. -/
theorem refocused_power {x : ℕ → ℚ} (initial : x 0 = 1)
    (step : ∀ i, x (i+1) = x i/2) (k : ℕ) : 2^k*x k = 1 := by
  induction k with
  | zero => simp [initial]
  | succ k ih => rw [step, pow_succ]; linarith

/-- A deterministic sufficient budget on a path whose crossing counts
are bounded. The probability of this event comes from the walk argument. -/
theorem live_from_crossings {n lo hi shift : ℕ} {b : ℚ} (hb : 0 ≤ b)
    (fuel : 8*(n:ℚ)+5 ≤ b^2)
    (left : lo ≤ n) (right : hi ≤ n) (offset : shift ≤ 1) :
    1 ≤ b * power (lo+hi+shift) := by
  have h : ((lo+hi+shift:ℕ):ℚ) ≤ 2*(n:ℚ)+1 := by
    exact_mod_cast local_time left right offset
  exact sufficient hb (by linarith)

/-- Compare reproductive output at cost one third of the reward, given
the stopped-scan and centre-escape bounds proved in the note. -/
theorem opposite_selection {x good bad gain base : ℚ}
    (hx : 0 < x) (hg : 0 < gain) (failure : (2*x+1)*(1-good) ≤ x)
    (success : 2*x*bad < x) :
    3*base < 2*(base-gain/3+gain*good)+(base-gain/3) ∧
    2*(base-gain/3+gain*bad)+(base-gain/3) < 3*base := by
  have above : 1/2 < good := by
    apply (mul_lt_mul_iff_right₀ (show 0 < 2*x+1 by positivity)).mp
    linarith
  have below : bad < 1/2 := by
    apply (mul_lt_mul_iff_right₀ (show 0 < 2*x by positivity)).mp
    linarith
  constructor
  · exact spread.mpr ((against_tie hg).mpr above)
  · nlinarith [mul_lt_mul_of_pos_left below hg]

end KitSpread
