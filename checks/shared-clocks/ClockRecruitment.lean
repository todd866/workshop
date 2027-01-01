import Mathlib

/-! Population feedback. Scalar dynamics and bounds used in CLOCK_RECRUITMENT.
The field representation and probability estimates are analytic inputs. -/
namespace ClockRecruitment
noncomputable section
open Real Finset Filter Topology

/-- Common mode normalization cancels the incoming field without a central read. -/
theorem row_update (m : ℕ) (hm : 0 < m) (r u h : ℝ) (hr : r^2 = m)
    (q p : ℕ → ℝ) (S : ℝ → ℝ) :
    u + h - (∑ i ∈ range m, p i)/r +
      (∑ i ∈ range m, (-(u/r + q i) - 20*S (u/r + q i)))/r =
    -20/r * (∑ i ∈ range m, S (u/r + q i)) + h -
      ((∑ i ∈ range m, q i) + (∑ i ∈ range m, p i))/r := by
  have hn : r ≠ 0 := by
    intro hz
    subst r
    have hmp : 0 < (m:ℝ) := by exact_mod_cast hm
    linarith
  rw [sum_sub_distrib,sum_neg_distrib,sum_add_distrib,sum_const,card_range,
      nsmul_eq_mul,← mul_sum,← hr]
  field_simp
  ring

theorem signed_vote (m bad vote : ℝ) (hm : 0 < m) (hb : 4*bad ≤ m)
    (hv : (m-bad)-bad ≤ vote) : 1/2 ≤ vote/m := by
  rw [le_div_iff₀ hm]
  linarith

/-- The bound tolerates any decision about recruitment on this very row. -/
theorem protected_step (r r' v z : ℝ) (hr : 0 < r) (hn : r' ≤ (3/2)*r)
    (hv : 1/2 ≤ v) (hz : |z| ≤ 3*r) :
    4*r' ≤ -(-20*r*v + z) := by
  nlinarith [(abs_le.mp hz).2]

theorem scale_change (m n r t : ℝ) (hm : 1 ≤ m) (hn : n ≤ m+1)
    (hr : 0 ≤ r) (hr2 : r^2 = m) (ht : t^2 = n) : t ≤ 3/2*r := by
  by_contra! h
  nlinarith

theorem read_sign (u q : ℝ) (hu : 4 ≤ u) (hq : |q| ≤ 2) :
    2 ≤ u+q := by linarith [(abs_le.mp hq).1]

/-- A concave mean clipped response above 1/2 at 4 suffices. -/
theorem escape_drift (r u μ : ℝ) (hr : 0 < r)
    (hx : u/r/8 ≤ μ) : 5/2*u ≤ 20*r*μ := by
  have h : u/r ≤ 8*μ := by linarith
  rw [div_le_iff₀ hr] at h
  linarith

theorem escape_step (u v μ : ℝ) (hd : 5/2*|u| ≤ |μ|)
    (he : |v-μ| ≤ |u|/2) : 2*|u| ≤ |v| := by
  have h := abs_add_le (μ-v) v
  rw [sub_add_cancel,abs_sub_comm] at h
  linarith

theorem escape_errors (n : ℕ) :
    (∑ j ∈ range n, (1:ℝ)/5 * (1/4)^j) ≤ 4/15 := by
  have h : (∑ j ∈ range n, (1:ℝ)/5 * (1/4)^j) = 4/15 * (1-(1/4)^n) := by
    induction n with
    | zero => norm_num
    | succ i ih => rw [sum_range_succ,ih,pow_succ]; ring
  rw [h]
  linarith [show (0:ℝ) ≤ (1/4)^n by positivity]

theorem block_escape (k : ℕ) (u : ℕ → ℝ) (m : ℕ → ℝ)
    (hs : 100 ≤ |u 0|) (hend : 4 * √(m k) ≤ 100*2^k)
    (hstep : ∀ j < k, |u j| < 4 * √(m j) → 2*|u j| ≤ |u (j+1)|) :
    ∃ i ≤ k, 4 * √(m i) ≤ |u i| := by
  by_contra! h
  have h' : ∀ i ≤ k, 100*2^i ≤ |u i| := by
    intro i
    induction i with
    | zero => intro; simpa using hs
    | succ i ih =>
      intro hi
      rw [pow_succ]
      linarith [ih (by omega),hstep i (by omega) (h i (by omega))]
  linarith [h k le_rfl,h' k le_rfl]

/-- Write r = 2^(-m), p = conditional birth probability and
e = conditional chance of a bad row. Birth and error may be dependent. -/
theorem birth_budget (r p e : ℝ) (hr : 0 ≤ r) (hp : r ≤ p) (he : e ≤ 5*r^2) :
    e + 10*((1-p)*r + p*(r/2)) ≤ 10*r := by nlinarith

theorem birth_shrink (r p : ℝ) (hr : 0 ≤ r) (hp : r ≤ p) :
    (1-p)*r + p*(r/2) ≤ r-r^2/2 := by nlinarith

theorem birth_growth (w p : ℝ) (hp : p*w ≤ 1) :
    (1-p)*w + p*(4*w/3) ≤ w+1/3 := by linarith

theorem mean_upper (w : ℕ → ℝ) (hw : ∀ i, w (i+1) ≤ w i + 1/3) (n : ℕ) :
    w n ≤ w 0 + n/3 := by
  induction n with
  | zero => simp
  | succ i ih => rw [Nat.cast_succ]; linarith [hw i]

theorem reciprocal_step (d a b : ℝ) (hd : 2 ≤ d) (ha : a ≤ 2/d)
    (hb : b ≤ a-a^2/2) : b ≤ 2/(d+1) := by
  have h : 2/d ≤ 1 := by rw [div_le_iff₀ (by linarith : 0 < d)]; linarith
  have hl : b ≤ 2/d - (2/d)^2/2 := by nlinarith
  refine le_trans hl ?_
  have h' : 0 < d := by linarith
  field_simp
  nlinarith

theorem mean_lower (r : ℕ → ℝ) (h0 : r 0 ≤ 1)
    (h : ∀ i, r (i+1) ≤ r i - (r i)^2/2) (n : ℕ) : r n ≤ 2/(n+2:ℝ) := by
  induction n with
  | zero => simpa using (show r 0 ≤ 2/2 by linarith)
  | succ i ih =>
    rw [Nat.cast_succ,show (i:ℝ)+1+2 = i+2+1 by ring]
    exact reciprocal_step _ _ _ (by simp) ih (h i)

/-- A uniform bound on failure mass over all finite future windows. -/
theorem late_errors (r e : ℕ → ℝ) (hr : ∀ i, 0 ≤ r i) (h0 : r 0 ≤ 1)
    (h : ∀ i, r (i+1) ≤ r i - (r i)^2/2)
    (cost : ∀ i, e i + 10*r (i+1) ≤ 10*r i) (n k : ℕ) :
    (∑ j ∈ range k, e (n+j)) ≤ 20/(n+2:ℝ) := by
  have ht : (∑ j ∈ range k, e (n+j)) + 10*r (n+k) ≤ 10*r n := by
    induction k with
    | zero => simp
    | succ i ih =>
      rw [sum_range_succ, ← Nat.add_assoc]
      linarith [cost (n+i)]
  have hl := mean_lower r h0 h n
  rw [show (20:ℝ)/(n+2:ℝ) = 10*(2/(n+2:ℝ)) by ring]
  linarith [hr (n+k)]

theorem repeat_block (a : ℕ → ℝ) (p : ℝ) (h0 : a 0 ≤ 1)
    (hp : p ≤ 1) (hs : ∀ n, a (n+1) ≤ (1-p)*a n) (k : ℕ) :
    a k ≤ (1-p)^k := by
  induction k with
  | zero => simpa
  | succ i ih =>
    rw [pow_succ']
    exact (hs i).trans (mul_le_mul_of_nonneg_left ih (by linarith))

theorem block_limit (p : ℝ) (hp : 0 < p) (hp' : p ≤ 1) :
    Tendsto (fun k : ℕ => (1-p)^k) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)

/-- If a correct margin recurs past the last bad row, polarity is fixed
after multiplying by the alternating sign. -/
theorem lock (u y : ℕ → ℝ) (n : ℕ) (s : ℝ)
    (hsign : |s| = 1) (hs : 4 ≤ s*u n)
    (step : ∀ j ≥ n, ∀ b : ℝ, |b| = 1 → 4 ≤ b*u j → 4 ≤ (-b)*u (j+1) ∧ 2 ≤ b*y j)
    (i : ℕ) : 2 ≤ ((-1:ℝ)^i*s)*y (n+i) := by
  have sign : ∀ i : ℕ, |(-1:ℝ)^i*s| = 1 := by intro i; simp [abs_mul,abs_pow,hsign]
  have h : 4 ≤ ((-1:ℝ)^i*s)*u (n+i) := by
    induction i with
    | zero => simpa
    | succ i ih =>
      have hx := (step _ (by omega) _ (sign i) ih).1
      rw [pow_succ', ← Nat.add_assoc, show (-1:ℝ) * (-1)^i * s = -((-1)^i*s) by ring]
      exact hx
  exact (step _ (by omega) _ (sign i) h).2

theorem next_upper (r t v z : ℝ) (hr : 0 ≤ r) (h : r ≤ t)
    (hv : |v| ≤ 1) (hz : |z| ≤ 3*r) :
    |-20*r*v + z| ≤ 23*t := by
  have h' := abs_add_le (-20*r*v) z
  rw [abs_mul,abs_mul,abs_of_nonneg hr,abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 20)] at h'
  nlinarith

/-- A common bounded shift cannot protect a fixed jury from an extreme draw. -/
theorem jury_error (k : ℕ) (hk : 0 < k) (u : ℝ) (hu : u ≤ 23) (q : ℕ → ℝ)
    (hq : ∀ i ∈ range k, q i ≤ -24) :
    (∑ i ∈ range k, (u+q i))/k ≤ -1 := by
  rw [div_le_iff₀ (by positivity : 0 < (k:ℝ))]
  have h := sum_le_sum (s := range k) (fun i hi =>
    (show u+q i ≤ -1 by linarith [hq i hi]))
  simpa [mul_comm] using h

/-- The field carried to the next row has bounded mean square per site
provided the noise has bounded second moment. -/
theorem signal_energy (a b : ℝ) (ha : |a| ≤ 20) :
    (a+b)^2 ≤ 800+2*b^2 := by
  nlinarith [abs_le.mp ha,sq_nonneg (a-b)]

/-- Sign selection is unique once the first row of a locked tail is fixed. -/
theorem distinct_phases (a y : ℝ) (h : 2 ≤ a*y) : ¬ 2 ≤ (-a)*y := by
  intro hc
  linarith

/-- A bounded jury sampled before the kicks has no persistent tail
if the conditional chance of error is bounded below. -/
theorem no_jury_tail (a : ℕ → ℝ) (p err : ℝ) (h0 : a 0 ≤ 1)
    (hp : 0 < p) (hp' : p ≤ 1) (hs : ∀ n, a (n+1) ≤ (1-p)*a n)
    (he : ∀ n, err ≤ a n) : err ≤ 0 := by
  exact le_of_tendsto_of_tendsto' tendsto_const_nhds (block_limit p hp hp')
    (fun n => (he n).trans (repeat_block a p h0 hp' hs n))

theorem sign_product (a b s : ℝ) (hs : |s| = 1) (ha : 2 ≤ s*a) (hb : 2 ≤ s*b) :
    4 ≤ a*b := by
  have h : 4 ≤ (s*a)*(s*b) := by nlinarith
  have ht : s^2 = 1 := by rw [← sq_abs,hs]; norm_num
  rwa [show s*a*(s*b) = s^2*(a*b) by ring,ht,one_mul] at h

/-- In sign coordinates, agreement with the chosen phase on a whole tail
controls every two-read correlation at once. -/
theorem correlation (good diff : ℝ) (hg : good ≤ 1-diff) (hd : 0 ≤ diff) :
    |(1-2*diff) - 1| ≤ 2*(1-good) := by
  rw [abs_le]
  constructor <;> linarith

theorem uniform_lag (q : ℕ → ℝ) (c : ℕ → ℕ → ℝ)
    (hc : ∀ n k, |c n k - 1| ≤ 2*(1-q n))
    (hq : Tendsto q atTop (𝓝 1)) (lag : ℕ → ℕ) :
    Tendsto (fun n => c n (lag n)) atTop (𝓝 1) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have h := (Metric.tendsto_nhds.mp hq) (ε/2) (by positivity)
  filter_upwards [h] with n hn
  rw [Real.dist_eq,abs_lt] at hn
  rw [Real.dist_eq]
  linarith [hc n (lag n)]

end
end ClockRecruitment

#print axioms ClockRecruitment.row_update
#print axioms ClockRecruitment.signed_vote
#print axioms ClockRecruitment.protected_step
#print axioms ClockRecruitment.scale_change
#print axioms ClockRecruitment.read_sign
#print axioms ClockRecruitment.escape_drift
#print axioms ClockRecruitment.escape_step
#print axioms ClockRecruitment.escape_errors
#print axioms ClockRecruitment.block_escape
#print axioms ClockRecruitment.birth_budget
#print axioms ClockRecruitment.birth_shrink
#print axioms ClockRecruitment.birth_growth
#print axioms ClockRecruitment.mean_upper
#print axioms ClockRecruitment.reciprocal_step
#print axioms ClockRecruitment.mean_lower
#print axioms ClockRecruitment.late_errors
#print axioms ClockRecruitment.repeat_block
#print axioms ClockRecruitment.block_limit
#print axioms ClockRecruitment.lock
#print axioms ClockRecruitment.next_upper
#print axioms ClockRecruitment.jury_error
#print axioms ClockRecruitment.signal_energy
#print axioms ClockRecruitment.distinct_phases
#print axioms ClockRecruitment.no_jury_tail
#print axioms ClockRecruitment.sign_product
#print axioms ClockRecruitment.correlation
#print axioms ClockRecruitment.uniform_lag
