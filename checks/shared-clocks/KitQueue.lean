import Mathlib

namespace KitQueue

-- A raw action sends the local sign x into the residual. The two
-- corrections retain the parity of the actual disturbances when aligned.
theorem raw (x z : Bool) : (z ^^ (x ^^ z)) = x := by decide +revert
theorem tag (x z w : Bool) :
    ((x ^^ z) ^^ (x ^^ w)) = (z ^^ w) := by decide +revert

theorem survival_test (L a : ℝ) (h : 0 < L) :
    (3/4*(2*L-1)+1/4)/(2*L) < ((L-1)*(a-1/8)+3/8)/L ↔
    7*L-6 < 8*(L-1)*a := by
  field_simp
  constructor <;> intro e <;> linarith

theorem complete_alignment (L : ℕ) :
    7*(L : ℝ)-6 < 8*(L-1 : ℝ)*1 ↔ 3 ≤ L := by
  have he : 7*(L : ℝ)-6 < 8*(L-1 : ℝ)*1 ↔ 2 < (L : ℝ) := by
    constructor <;> intro e <;> linarith
  rw [he]
  exact_mod_cast (show 2 < L ↔ 3 ≤ L from Iff.rfl)

-- Work is measured in sixteenths. If an idle end is present,
-- independent noise caps agreement at 3/4. Otherwise every non-raw
-- controller pays at least three sixteenths.
theorem idle_bound (p : ℝ) (hp : 0 ≤ p) :
    (3/4)*(1-p)+(1/4)*p ≤ 3/4 := by linarith

theorem pilot_loss (p fee : ℝ) (h : p ≤ 1) (hc : 3 ≤ fee) :
    16*p-fee ≤ 14-1 := by linarith

theorem budget (P E W D U M B : ℝ)
    (sum_cap : 16*W + 12*D + U + 32*M ≤ 14*P+E)
    (service : 14*P-16*B ≤ 16*W) :
    12*D + U + 32*M ≤ E+16*B := by linarith

theorem skew (x y matched dx dy bx by' : ℕ)
    (hx : x = matched+dx+bx) (hy : y = matched+dy+by')
    (hbx : bx ≤ 1) (hby : by' ≤ 1) :
    x ≤ y+dx+1 ∧ y ≤ x+dy+1 := by omega

-- q_i is the pending count at the left minus the right on link i.
theorem shift (x y dLeft dRight q : ℤ)
    (h : q = (x-dLeft)-(y-dRight)) :
    q = x-y+(dRight-dLeft) := by omega

theorem post_preserves (a b : ℤ) : (a-1)+(b+1) = a+b := by omega

def rate (a b : ℤ) : ℤ :=
  if a < 0 ∨ b > 0 ∨ a > 1 ∨ b < -1 then 0
  else if a = -b then 2 else 1

-- Entries outside the legal square contribute zero to incoming weight.
theorem local_balance (a b : ℤ) (ha : -1 ≤ a ∧ a ≤ 1) (hb : -1 ≤ b ∧ b ≤ 1) :
    rate a b - rate (a+1) (b-1) = a-b := by
  unfold rate
  split_ifs <;> omega

theorem live_pair (a b : ℤ) (ha : -1 ≤ a ∧ a ≤ 1) (hb : -1 ≤ b ∧ b ≤ 1) :
    0 < rate a b ↔ 0 ≤ a ∧ b ≤ 0 := by
  unfold rate
  split_ifs <;> omega

theorem reverse_legal (a b : ℤ) (h : 0 < rate a b) :
    -1 ≤ a-1 ∧ a-1 ≤ 1 ∧ -1 ≤ b+1 ∧ b+1 ≤ 1 := by
  unfold rate at h
  split_ifs at h <;> omega

theorem adjusted_sign (a b p l r : ℤ)
    (hl : (l-p-a)%2 = 0) (hr : (p-r-b)%2 = 0) :
    (l-(p+1)-(a-1))%2 = 0 ∧ ((p+1)-r-(b+1))%2 = 0 := by omega

-- Four times the expected accepted fraction times n(n-1).
def num (n h k : ℝ) := 4*n*(n-1) + (4-6*n)*k + 3*k*k - h*h

theorem count_pairs (n h k : ℝ) :
    4*((n-k)*(n-k-1) + (n-k)*k/2 + ((k+h)/2)*((k-h)/2)) = num n h k := by
  unfold num
  ring

theorem occupancy_penalty (n h k l : ℝ) (hk : k+2 ≤ l) (hl : l ≤ n) :
    num n h l < num n h k := by
  unfold num
  have eq : (4-6*n)*k+3*k*k - ((4-6*n)*l+3*l*l) =
      (l-k)*(6*n-4-3*(l+k)) := by ring
  linarith [mul_pos (show 0 < l-k by linarith) (show 0 < 6*n-4-3*(l+k) by linarith)]

theorem winding_penalty (n h k : ℝ) (hh : 0 ≤ h) :
    num n (h+2) k < num n h k := by
  unfold num
  nlinarith

noncomputable def ratio (h k : ℝ) := (k-h)/(k+h+2)

theorem more_weight (h k l : ℝ) (hh : 0 ≤ h) (hk : h ≤ k) (hl : k ≤ l) :
    ratio h k ≤ ratio h l := by
  unfold ratio
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith [mul_le_mul_of_nonneg_left hl hh]

-- Tilting a finite law away from high values lowers their average.
theorem tilt {ι : Type*} (s : Finset ι) (w r f : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i)
    (h : ∀ i ∈ s, ∀ j ∈ s, (r i-r j)*(f i-f j) ≤ 0) :
    (∑ i ∈ s, w i*r i*f i)*(∑ i ∈ s, w i) ≤
      (∑ i ∈ s, w i*r i)*(∑ i ∈ s, w i*f i) := by
  have hp : ∀ i ∈ s, ∀ j ∈ s,
      (w i*r i*f i)*w j+w i*(w j*r j*f j) ≤
      (w i*r i)*(w j*f j)+(w i*f i)*(w j*r j) := by
    intro i hi j hj
    have hh := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (hw i hi) (hw j hj)) (h i hi j hj)
    linarith
  have t := Finset.sum_le_sum (s := s) (fun i hi =>
    Finset.sum_le_sum (s := s) (fun j hj => hp i hi j hj))
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul] at t
  linarith

-- The occupancy k has the parity of h. For real embeddings of this
-- lattice, any two unequal entries have distance at least two.
theorem strict_selection (s : Finset ℝ) (n h : ℝ) (w : ℝ → ℝ)
    (hh : 0 ≤ h) (hk : ∀ k ∈ s, h ≤ k ∧ k ≤ n)
    (sep : ∀ k ∈ s, ∀ l ∈ s, k < l → k+2 ≤ l)
    (hw : ∀ k ∈ s, 0 ≤ w k)
    (mass : 0 < ∑ k ∈ s, w k)
    (next : 0 < ∑ k ∈ s, w k*ratio h k) :
    (∑ k ∈ s, w k*ratio h k*num n (h+2) k)/(∑ k ∈ s, w k*ratio h k) <
    (∑ k ∈ s, w k*num n h k)/(∑ k ∈ s, w k) := by
  have pair : ∀ k ∈ s, ∀ l ∈ s, k < l →
      (ratio h k-ratio h l)*(num n h k-num n h l) ≤ 0 := by
    intro k hks l hls kl
    exact mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (more_weight h k l hh (hk k hks).1 kl.le))
      (sub_nonneg.mpr (occupancy_penalty n h k l
        (sep k hks l hls kl) (hk l hls).2).le)
  have bound := tilt s w (ratio h) (num n h) hw (by
    intro k hks l hls
    rcases lt_trichotomy k l with lt | eq | gt
    · exact pair k hks l hls lt
    · simp [eq]
    · linarith [pair l hls k hks gt])
  have step : (∑ k ∈ s, w k*ratio h k*num n (h+2) k) =
      (∑ k ∈ s, w k*ratio h k*num n h k) -
        (∑ k ∈ s, w k*ratio h k)*(4*h+4) := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    unfold num
    ring
  rw [div_lt_div_iff₀ next mass, step]
  have pos := mul_pos (mul_pos next (show 0 < 4*h+4 by linarith)) mass
  linarith

theorem two_boundary_marks (n : ℕ) (h : 2 ≤ n) :
    ((1:ℝ)/4)^n ≤ 1/16 := by
  have e := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num : (1:ℝ)/4 ≤ 1) h
  norm_num at e
  exact e

theorem parity_success (p : ℝ) (h : |2*p-1| ≤ 1/16) :
    p ≤ 17/32 ∧ 1-p ≤ 17/32 := by
  rw [abs_le] at h
  constructor <;> linarith

-- In the three-site experiment there are two pending packets at
-- startup. Count only real settlements, even at the first attempt.
def paid (a b : ℤ) : ℤ :=
  rate a b * ((if a = 1 then 1 else 0) + (if b = -1 then 1 else 0))

theorem one_attempt (x y z : ℤ) (x0 : -1 ≤ x) (x1 : x ≤ 1)
    (y0 : -1 ≤ y) (y1 : y ≤ 1) (z0 : -1 ≤ z) (z1 : z ≤ 1)
    (full : |x|+|y|+|z| = 2) :
    (x+y+z = 0 → 2 ≤ paid x y+paid y z+paid z x) ∧
    (|x+y+z| = 2 → paid x y+paid y z+paid z x = 1) := by
  interval_cases x <;> interval_cases y <;> interval_cases z <;>
    revert full <;> decide

theorem paid_gap (zero other : ℝ) (hz : 13/8*(2/6) ≤ zero)
    (ho : other ≤ 15/8*(1/6)) : 11/48 ≤ zero-other := by
  linarith

theorem repair (k h : ℝ) (hk : 0 < k) (hh : 0 < h) :
    1/2 < ((k+h)/2)/k := by
  rw [lt_div_iff₀ hk]
  linarith

-- Asymmetric access. A and B are the unbiased yield and its slope
-- at winding two, C is the yield at zero (independent of the bias).
theorem crossing (A B C b : ℝ) (hB : 0 < B) :
    C < A + b*B ↔ (C-A)/B < b := by
  rw [div_lt_iff₀ hB]
  constructor <;> intro h <;> linarith

-- Conditional on the limiting occupied fraction from the counting
-- argument, p is the *empty* fraction and r is winding per site.
noncomputable def profile (p r b : ℝ) := (3*p*p+p)/2 + b*r*p

theorem profile_gap (p r b : ℝ) (h : r^2 = (1-3*p)*(1+p)) :
    6*(1+p)*(profile p r b - 1/3) = r*(6*b*p*(1+p)-r*(2+3*p)) := by
  unfold profile
  linear_combination (2+3*p)*h

theorem extensive_advantage (p b : ℝ) (hp : 0 ≤ p) (hb : 0 < b) (hb' : b ≤ 1/2)
    (h : (b/2)^2 = (1-3*p)*(1+p)) :
    1/3 < profile p (b/2) b := by
  have hp' : 1/4 ≤ p := by
    by_contra! bad
    nlinarith [mul_nonneg hp (sub_nonneg.mpr bad.le), sq_le_sq' (by linarith : -(1/2) ≤ b) hb']
  have pos : 0 < 6*b*p*(1+p) - b/2*(2+3*p) := by
    have aux : 0 < 12*p^2+9*p-2 := by nlinarith [sq_nonneg p]
    linarith [mul_pos hb aux]
  have t := profile_gap p (b/2) b h
  have win : 0 < 6*(1+p)*(profile p (b/2) b - 1/3) :=
    t.symm ▸ mul_pos (by positivity) pos
  exact sub_pos.mp (pos_of_mul_pos_right win (by positivity))

-- The two input limits come from trinomial counts, proved in the note.
open Filter in
theorem threshold_limit (gap slope : ℕ → ℝ)
    (hgap : Tendsto (fun n : ℕ => (n : ℝ)^2 * gap n) atTop (nhds (3/2 : ℝ)))
    (hslope : Tendsto (fun n : ℕ => (n : ℝ) * slope n) atTop (nhds (2/3 : ℝ))) :
    Tendsto (fun n : ℕ => (n : ℝ) * (gap n / slope n)) atTop (nhds (9/4 : ℝ)) := by
  have lim := hgap.div hslope (by norm_num)
  rw [show (3/2 : ℝ)/(2/3) = 9/4 by norm_num] at lim
  apply lim.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  change (n : ℝ)^2 * gap n / (n * slope n) = n * (gap n / slope n)
  have hn' : (n : ℝ) ≠ 0 := by positivity
  rw [sq, mul_assoc, mul_div_mul_left _ _ hn', mul_div_assoc]

end KitQueue
