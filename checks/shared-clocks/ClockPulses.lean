import Mathlib

/-! Algebra of the Riemann kernel, the integrated clock bound, and
the orientation test for the toroidal Einstein-scalar model in CLOCK_PULSES.md. -/
namespace ClockPulses
open Set intervalIntegral
open scoped Interval
noncomputable section

/-- Numerator of the (negative) characteristic kernel for the velocity. -/
def num (b T r : ℝ) := 1 + b * (2*T-r)
def den (b T t r : ℝ) := 1 + b*r*(2*T-r)/(2*t)

/-- e is D^(-5/2), kept as a positive weight. -/
def slope (b T t r e : ℝ) :=
  b * den b T t r * e / (4*t) + 3*num b T r*b*(T-r)*e/(8*t^2)
def tailD (b T t r e : ℝ) := b*(r-T)*den b T t r*e/(2*t)

theorem characteristic {t T r b : ℝ} (ht : t ≠ 0) :
    den b T t r + b*(2*T-r)*(2*t-r)/(2*t) = num b T r := by
  unfold den num
  field_simp
  ring

theorem near_slope {b T t r e : ℝ} (ht : 0 < t) (hb : 0 ≤ b)
    (he : 0 ≤ e) (hr : 0 ≤ r) (hu : t/2 ≤ T-r) :
    3*b^2*e/16 ≤ slope b T t r e := by
  have ha : t ≤ 2*T-r := by linarith
  have hn : b*t ≤ num b T r := by
    unfold num
    nlinarith [mul_le_mul_of_nonneg_left ha hb]
  have hd : 0 ≤ den b T t r := by
    unfold den
    have : 0 < 2*T-r := by linarith
    positivity
  have h := mul_le_mul hn hu (by positivity) ((show 0 ≤ b*t by positivity).trans hn)
  have hi := mul_le_mul_of_nonneg_right h (show 0 ≤ b*e by positivity)
  unfold slope
  refine le_add_of_nonneg_of_le (by positivity) ?_
  field_simp
  nlinarith

theorem far_slope {b T t r e : ℝ} (ht : 0 < T) (ht' : T ≤ t)
    (hb : 0 ≤ b) (he : 0 ≤ e) (hr : T ≤ r) (hu : r ≤ 2*T) :
    0 ≤ tailD b T t r e ∧ -(3/(2*T))*tailD b T t r e ≤ slope b T t r e := by
  have h : 0 < t := lt_of_lt_of_le ht ht'
  have ha : 0 ≤ 2*T-r := by linarith
  have hd : 0 ≤ den b T t r := by
    have : 0 < r := by linarith
    unfold den
    positivity
  have hc : T*num b T r ≤ 2*t*den b T t r := by
    unfold den num
    field_simp
    nlinarith [mul_nonneg (show 0 ≤ r-T by linarith) (mul_nonneg hb ha)]
  have hm : 0 ≤ r-T := by linarith
  unfold tailD slope
  refine ⟨by positivity, le_add_of_nonneg_of_le (by positivity) ?_⟩
  have hi := mul_le_mul_of_nonneg_right hc (show 0 ≤ b*(r-T)*e by positivity)
  field_simp
  nlinarith

/-- The first circuit gives a strictly positive contribution. The tail
    on the other side of the cone need not have the same sign. -/
theorem integrated_lower (f B D W : ℝ → ℝ) {L T m p F : ℝ}
    (hL : 0 ≤ L) (hT : L ≤ T) (hp : 0 ≤ p) (hF : 0 ≤ F)
    (hf : Continuous f) (hb : Continuous B) (hd : Continuous D)
    (hf' : ∀ x, 0 ≤ f x ∧ f x ≤ F)
    (hmain : ∀ x ∈ Icc 0 L, m ≤ B x)
    (hmid : ∀ x ∈ Icc L T, 0 ≤ B x)
    (hfar : ∀ x ∈ Icc T (2*T), 0 ≤ D x ∧ -p*D x ≤ B x)
    (hder : ∀ x ∈ [[T,2*T]], HasDerivAt W (D x) x)
    (hspan : W (2*T) - W T ≤ 1) :
    m*(∫ x in (0:ℝ)..L, f x) - p*F ≤ ∫ x in (0:ℝ)..2*T, B x*f x := by
  have hint : ∀ a b, IntervalIntegrable (fun x => B x*f x) MeasureTheory.volume a b := (hb.mul hf).intervalIntegrable (μ := MeasureTheory.volume)
  have h₁ := integral_mono_on hL ((continuous_const.mul hf).intervalIntegrable _ _)
    (hint 0 L) (fun x hx => mul_le_mul_of_nonneg_right (hmain x hx) (hf' x).1)
  simp only [Pi.mul_apply] at h₁
  rw [integral_const_mul] at h₁
  have h₂ : 0 ≤ ∫ x in L..T, B x*f x :=
    integral_nonneg hT fun x hx => mul_nonneg (hmid x hx) (hf' x).1
  have h₃ : ∀ x ∈ Icc T (2*T), -(p*F)*D x ≤ B x*f x := by
    intro x hx
    have hl := (hfar x hx).1
    have hh := mul_le_mul_of_nonneg_right (hfar x hx).2 (hf' x).1
    nlinarith [mul_le_mul_of_nonneg_right (hf' x).2 (mul_nonneg hp hl)]
  have h₄ := integral_mono_on (show T ≤ 2*T by linarith)
    ((continuous_const.mul hd).intervalIntegrable _ _) (hint T (2*T)) h₃
  simp only [Pi.mul_apply] at h₄
  rw [integral_const_mul, integral_eq_sub_of_hasDerivAt hder (hd.intervalIntegrable _ _)] at h₄
  have hs := mul_le_mul_of_nonneg_left hspan (mul_nonneg hp hF)
  rw [← integral_add_adjacent_intervals (hint 0 T) (hint T (2*T)),
      ← integral_add_adjacent_intervals (hint 0 L) (hint L T)]
  linarith

theorem mean_zero_has_zero {L : ℝ} (hL : 0 < L) (f : ℝ → ℝ) (hf : Continuous f)
    (hz : (∫ x in (0:ℝ)..L, f x) = 0) : ∃ z ∈ Icc 0 L, f z = 0 := by
  by_contra! h
  have hn : ∀ g : ℝ → ℝ, Continuous g → (∫ x in (0:ℝ)..L, g x) = 0 →
      (∀ z ∈ Icc 0 L, g z ≠ 0) → 0 < g 0 → False := by
    intro g hg hi hne hg0
    have hp : ∀ x ∈ Ioc 0 L, 0 ≤ g x := by
      intro x hx
      by_contra! hneg
      obtain ⟨y, hy, he⟩ := intermediate_value_Icc' hx.1.le hg.continuousOn
        (show (0:ℝ) ∈ Icc (g x) (g 0) from ⟨hneg.le, hg0.le⟩)
      exact hne y ⟨hy.1, hy.2.trans hx.2⟩ he
    exact (integral_pos hL hg.continuousOn hp ⟨0, ⟨le_rfl,hL.le⟩, hg0⟩).ne' hi
  rcases (h 0 ⟨le_rfl,hL.le⟩).lt_or_gt with hl | hg
  · exact hn (fun x => -f x) hf.neg (by rw [integral_neg, hz, neg_zero])
      (fun x hx => neg_ne_zero.mpr (h x hx)) (by linarith)
  · exact hn f hf hz h hg

def flux (c x y : ℝ) := x^2 + 2*c*x*y + y^2

theorem initial_blind {x y : ℝ} (h : x*y = 0) (c d : ℝ) :
    flux c x y = flux d x y := by
  unfold flux
  linear_combination 2*(c-d)*h

theorem null_lower {c x y m : ℝ} (hc : c^2 ≤ 1) (hm : m^2 ≤ x^2 ∨ m^2 ≤ y^2) :
    (1-c^2)*m^2 ≤ flux c x y := by
  unfold flux
  rcases hm with hl | hr
  · nlinarith [mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hc), sq_nonneg (y+c*x)]
  · nlinarith [mul_le_mul_of_nonneg_left hr (sub_nonneg.mpr hc), sq_nonneg (x+c*y)]

/-- A continuous zero-mean projection forces a small flux somewhere.
    Both lower and upper estimates have the same squared sine factor. -/
theorem null_upper {L c M : ℝ} (hL : 0 < L) (hc : c^2 ≤ 1)
    (x y : ℝ → ℝ) (hx : Continuous x) (hy : Continuous y)
    (hz : (∫ u in (0:ℝ)..L, x u+c*y u) = 0) (hm : ∀ u ∈ Icc 0 L, (y u)^2 ≤ M^2) :
    ∃ u ∈ Icc 0 L, flux c (x u) (y u) ≤ (1-c^2)*M^2 := by
  obtain ⟨u, hu, he⟩ := mean_zero_has_zero hL (fun u => x u + c*y u)
    (by fun_prop) hz
  refine ⟨u, hu, ?_⟩
  change x u + c*y u = 0 at he
  unfold flux
  nlinarith [mul_le_mul_of_nonneg_left (hm u hu) (sub_nonneg.mpr hc),
    congrArg (fun w : ℝ => w^2) he]

theorem all_orientations {L c M m : ℝ} (hL : 0 < L) (hc : c^2 ≤ 1) (hp : 0 < m)
    (x y : ℝ → ℝ) (hx : Continuous x) (hy : Continuous y)
    (hz : (∫ u in (0:ℝ)..L, x u+c*y u) = 0) (hm : ∀ u ∈ Icc 0 L, (y u)^2 ≤ M^2)
    (hit : ∀ u ∈ Icc 0 L, m^2 ≤ (x u)^2 ∨ m^2 ≤ (y u)^2) :
    (∀ u ∈ Icc 0 L, 0 < flux c (x u) (y u)) ↔ c^2 < 1 := by
  constructor
  · intro h
    obtain ⟨u, hu, hb⟩ := null_upper hL hc x y hx hy hz hm
    exact lt_of_le_of_ne hc fun he => by rw [he] at hb; linarith [h u hu]
  · intro he u hu
    exact lt_of_lt_of_le (mul_pos (sub_pos.mpr he) (sq_pos_of_pos hp))
      (null_lower hc (hit u hu))

theorem causal_rate {a b m M v : ℝ} (ha : m ≤ a+b ∧ a+b ≤ M)
    (hb : m ≤ a-b ∧ a-b ≤ M) (hv : -1 ≤ v ∧ v ≤ 1) :
    m ≤ a+v*b ∧ a+v*b ≤ M := by
  have hp : 0 ≤ 1+v := by linarith
  have hn : 0 ≤ 1-v := by linarith
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left ha.1 hp, mul_le_mul_of_nonneg_left hb.1 hn]
  · nlinarith [mul_le_mul_of_nonneg_left ha.2 hp, mul_le_mul_of_nonneg_left hb.2 hn]

theorem timelike {a b m : ℝ} (hp : 0 < m) (ha : m ≤ a+b) (hb : m ≤ a-b) :
    0 < a ∧ b^2-a^2 ≤ -m^2 := by
  constructor
  · linarith
  · nlinarith [mul_le_mul ha hb hp.le (hp.le.trans ha)]

/-- The alternating tail from a sign-reversing packet can never remove
    the first two-image margin. -/
theorem paired_images (a : ℕ → ℝ) (hd : Antitone a) (n : ℕ) :
    a 0 - a 1 ≤ ∑ i ∈ Finset.range (n+1), (a (2*i) - a (2*i+1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    exact le_add_of_le_of_nonneg ih (sub_nonneg.mpr (hd (Nat.le_succ _)))

theorem image_limit (a : ℕ → ℝ) (hd : Antitone a) {v : ℝ}
    (hl : Filter.Tendsto (fun n => ∑ i ∈ Finset.range (n+1), (a (2*i)-a (2*i+1)))
      Filter.atTop (nhds v)) : a 0-a 1 ≤ v :=
  ge_of_tendsto' hl (paired_images a hd)

/-- Distinct readouts of a fourth-order probe can have identical
    quadratic expectations. -/
theorem ensemble_gap (x y : ℝ) :
    (flux 1 x y + flux (-1) x y)/2 = flux 0 x y ∧
    (flux 1 x y ^ 2 + flux (-1) x y ^ 2)/2 - flux 0 x y ^ 2 = 4*x^2*y^2 := by
  unfold flux
  constructor <;> ring

/-- For a nonzero angle with known squared-sine margin, how far
    may the two incoming profiles drift? -/
theorem robust_response {a b m δ : ℝ} (hs : δ < m)
    (ha : m ≤ |a|) (hb : |b-a| ≤ δ) : (m-δ)^2 ≤ b^2 := by
  have h : m-δ ≤ |b| := by
    have h' := abs_add_le (a-b) b
    rw [sub_add_cancel, abs_sub_comm] at h'
    linarith
  simpa using pow_le_pow_left₀ (sub_nonneg.mpr hs.le) h 2

/-- First two projected pair moments in normalized units.
    r and s are ratios of momentum sector weights. -/
theorem pair_defect {r s e j k : ℝ} (hj : j = r) (hk : k = s+e)
    (hs : s ≤ 1) : k-2*j+1 ≤ 2*(1-r)+e := by linarith

theorem defect_vanishes (r s e j k : ℕ → ℝ)
    (hj : ∀ n, j n = r n) (hk : ∀ n, k n = s n+e n)
    (hr : Filter.Tendsto r Filter.atTop (nhds 1))
    (hs : Filter.Tendsto s Filter.atTop (nhds 1))
    (he : Filter.Tendsto e Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun n => k n - 2*j n + 1) Filter.atTop (nhds 0) := by
  have h := ((hs.add he).sub (hr.const_mul 2)).add_const 1
  norm_num at h
  simpa only [hj, hk] using h

theorem miss_penalty (x : ℝ) : (if x ≤ 1/2 then (1:ℝ) else 0) ≤ 4*(x-1)^2 := by
  split
  · nlinarith
  · positivity

/-- Link the classical null test to the calibrated invariant pair
    expectation for the corresponding orientation preparation. -/
theorem calibrated_pair {L c M m W q : ℝ} (hL : 0 < L) (hc : c^2 ≤ 1) (hp : 0 < m)
    (x y : ℝ → ℝ) (hx : Continuous x) (hy : Continuous y)
    (hz : (∫ u in (0:ℝ)..L, x u+c*y u) = 0) (hm : ∀ u ∈ Icc 0 L, (y u)^2 ≤ M^2)
    (hit : ∀ u ∈ Icc 0 L, m^2 ≤ (x u)^2 ∨ m^2 ≤ (y u)^2)
    (hw : 0 < W) (hq : q = W*c^2) :
    (∀ u ∈ Icc 0 L, 0 < flux c (x u) (y u)) ↔ q < W := by
  rw [all_orientations hL hc hp x y hx hy hz hm hit, hq]
  constructor
  · exact fun h => by simpa using mul_lt_mul_of_pos_left h hw
  · exact fun h => lt_of_mul_lt_mul_left (by simpa using h : W*c^2 < W*1) hw.le

/-- Squared coefficients of the zero-eigenvalue vector in the
    equal-extra-occupation sector. Extend by zero beyond its support. -/
theorem null_coeff (n m : ℕ) (p : ℕ → ℝ)
    (h : ∀ k : ℕ, ((k:ℝ)+1)^2*p (k+1) = (↑(n-k):ℝ)*↑(m-k)*p k) (j : ℕ) :
    p j = ↑(n.choose j) * ↑(m.choose j) * p 0 := by
  induction j with
  | zero => simp
  | succ k ih =>
    have hn : (n.choose (k+1):ℝ)*(k+1) = n.choose k*(↑(n-k):ℝ) := by
      exact_mod_cast Nat.choose_succ_right_eq n k
    have hm : (m.choose (k+1):ℝ)*(k+1) = m.choose k*(↑(m-k):ℝ) := by
      exact_mod_cast Nat.choose_succ_right_eq m k
    apply mul_left_cancel₀ (show ((k:ℝ)+1)^2 ≠ 0 by positivity)
    rw [h, ih]
    linear_combination -(↑(m.choose (k+1)) * ((k:ℝ)+1) * p 0) * hn
      - (↑(n.choose k) * (↑(n-k):ℝ) * p 0) * hm

theorem weight_sum (n m : ℕ) :
    (∑ j ∈ Finset.range (m+1), n.choose j*m.choose j) = (n+m).choose m := by
  rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply Finset.sum_congr rfl
  intro i hi
  simp [Nat.choose_symm (show i ≤ m from Nat.le_of_lt_succ (Finset.mem_range.mp hi))]

theorem zero_probability (n m : ℕ) (p : ℕ → ℝ)
    (h : ∀ k : ℕ, ((k:ℝ)+1)^2*p (k+1) = (↑(n-k):ℝ)*↑(m-k)*p k)
    (hs : ∑ j ∈ Finset.range (m+1), p j = 1) :
    p 0 = 1 / (↑((n+m).choose m) : ℝ) := by
  have hc : 0 < (↑((n+m).choose m) : ℝ) := by
    exact_mod_cast Nat.choose_pos (show m ≤ n+m by omega)
  apply (eq_div_iff hc.ne').mpr
  rw [← weight_sum, Nat.cast_sum, Finset.mul_sum, ← hs]
  apply Finset.sum_congr rfl
  intro i _
  rw [Nat.cast_mul, mul_comm (p 0)]
  exact (null_coeff n m p h i).symm

theorem binomial_floor (n m : ℕ) (h : m ≤ n) : 2^m ≤ (n+m).choose m := by
  rw [← weight_sum, ← Nat.sum_range_choose m]
  apply Finset.sum_le_sum
  intro i hi
  have hi' : i ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  exact Nat.le_mul_of_pos_left _ (Nat.choose_pos (hi'.trans h))

theorem finite_certificate {x y z miss : ℝ} (hx : 75 ≤ x) (hy : 75 ≤ y)
    (hz : 1/1440000 ≤ z) (hp : miss ≤ (Real.exp (-x/2)+Real.exp (-y/2))/z) :
    miss < 1/1000000000 := by
  have he : (2.7:ℝ)^37 ≤ Real.exp 37 := by
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.7)
      (show 2.7 ≤ Real.exp 1 by linarith [Real.exp_one_gt_d9]) 37
    rw [← Real.exp_nat_mul] at h
    norm_num at h ⊢
    exact h
  have h₁ := Real.exp_le_exp.mpr (show -x/2 ≤ -37 by linarith)
  have h₂ := Real.exp_le_exp.mpr (show -y/2 ≤ -37 by linarith)
  have h₃ : Real.exp (-37) ≤ 1/(2.7:ℝ)^37 := by
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) he
  apply lt_of_le_of_lt hp
  rw [div_lt_iff₀ (show 0 < z by linarith)]
  linarith

theorem intensity {w f k : ℝ} (hw : 0.66 ≤ w) (hk : 1 ≤ k)
    (hf : w/(2*Real.pi)*(15/16)^8*0.94 ≤ f) :
    75 ≤ 100^2 * Real.pi*k*f^2 := by
  have hp := Real.pi_pos
  have hw' : 0.66/(2*3.15) ≤ w/(2*Real.pi) :=
    by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      linarith [Real.pi_lt_d2]
  have h₁ : 1/20 ≤ f := by linarith
  have h₂ : 3 ≤ Real.pi * k := by nlinarith [Real.pi_gt_three]
  have h₃ := mul_le_mul h₂ (pow_le_pow_left₀ (by norm_num) h₁ 2) (by norm_num) (by linarith)
  linarith

theorem momentum_floor {z : ℝ}
    (hz : 1/(Real.exp 1*Real.pi*100*1200) ≤ z) : 1/1440000 ≤ z := by
  refine le_trans (one_div_le_one_div_of_le (by positivity) ?_) hz
  nlinarith [Real.exp_one_lt_d9, Real.pi_lt_d2, Real.pi_pos, Real.exp_pos 1]

end
end ClockPulses

#print axioms ClockPulses.characteristic
#print axioms ClockPulses.near_slope
#print axioms ClockPulses.far_slope
#print axioms ClockPulses.integrated_lower
#print axioms ClockPulses.mean_zero_has_zero
#print axioms ClockPulses.initial_blind
#print axioms ClockPulses.null_lower
#print axioms ClockPulses.null_upper
#print axioms ClockPulses.all_orientations
#print axioms ClockPulses.causal_rate
#print axioms ClockPulses.timelike
#print axioms ClockPulses.paired_images
#print axioms ClockPulses.image_limit
#print axioms ClockPulses.ensemble_gap
#print axioms ClockPulses.robust_response
#print axioms ClockPulses.pair_defect
#print axioms ClockPulses.defect_vanishes
#print axioms ClockPulses.miss_penalty
#print axioms ClockPulses.calibrated_pair
#print axioms ClockPulses.null_coeff
#print axioms ClockPulses.weight_sum
#print axioms ClockPulses.zero_probability
#print axioms ClockPulses.binomial_floor
#print axioms ClockPulses.finite_certificate
#print axioms ClockPulses.intensity
#print axioms ClockPulses.momentum_floor
