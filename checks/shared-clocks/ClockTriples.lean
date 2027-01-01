import Mathlib

/-! Finite-depth obstructions to recruitment on a ternary tree.
See CLOCK_TRIPLES.md for the ensemble and infinite-tree argument. -/
namespace ClockTriples
noncomputable section

/-- Coordinated offsets preserve the relation under a common phase shift. -/
theorem advance {R : Type*} [CommRing R] (x y d a : R) :
    2*(y+a)-(x+a)+d = (2*y-x+d)+a := by ring

theorem recover_left {R : Type*} [CommRing R] (x y d : R) :
    2*y-(2*y-x+d)+d = x := by ring

theorem recover_middle {R : Type*} [CommRing R] (x y d b : R)
    (h : b*2=1) : b*((2*y-x+d)+x-d) = y := by
  linear_combination y*h

theorem half_inverse (m : ℕ) : ((2:ℤ)*(9*m+5)) - 1 = 9*(2*m+1) := by ring

/-- A shifted triple cannot be entirely inside the offset window. -/
theorem excluded (m x y z : ℤ) (hm : 0 < m)
    (a : 0 ≤ x) (b : x < m) (c : 0 ≤ y) (d : y < m)
    (e : 0 ≤ z) (f : z < m) : ¬ (9*m ∣ 2*y-x+3*m-z) := by
  rintro ⟨j,hj⟩
  rcases le_or_gt j 0 with h | h
  · nlinarith [mul_nonpos_of_nonneg_of_nonpos hm.le h]
  · have h1 : 1 ≤ j := by omega
    nlinarith [mul_le_mul_of_nonneg_left h1 hm.le]

theorem aligned_count (n : ℕ) :
    2*((n+1)^2+n^2) = (2*n+1)^2+1 := by ring

theorem aligned_mass (m : ℝ) (hm : 1 ≤ m) :
    1/162 ≤ (m^2+1)/(2*(9*m)^2) ∧ (m^2+1)/(2*(9*m)^2) ≤ 1/81 := by
  constructor <;> field_simp <;> nlinarith

def step (t q : ℝ) := 8/3*q^2 - (57-81*t)/32*q^3

theorem recursion (q t : ℝ) :
    8/9 * (3*q^2 - 2*(1-3*(1/9)+3*(1/9)^2-t)*(q/(8/9))^3) =
      step t q := by unfold step; ring

theorem monotone (t x y : ℝ) (ht : 0 ≤ t) (hx : 0 ≤ x)
    (h : x ≤ y) (hy : y ≤ 8/9) : step t x ≤ step t y := by
  have hy0 := hx.trans h
  have hx1 := h.trans hy
  have hs : x^2+x*y+y^2 ≤ 4/3*(x+y) := by
    nlinarith [mul_le_mul_of_nonneg_left hx1 hx, mul_le_mul_of_nonneg_left hy hy0,
      mul_le_mul_of_nonneg_left hy hx, mul_le_mul_of_nonneg_left hx1 hy0]
  have hc : 0 ≤ 8/3*(x+y)-(57-81*t)/32*(x^2+x*y+y^2) := by
    nlinarith [mul_nonneg ht (show 0 ≤ x^2+x*y+y^2 by positivity)]
  unfold step
  nlinarith only [mul_nonneg (sub_nonneg.mpr h) hc]

def fail (t : ℝ) : ℕ → ℝ
  | 0 => 8/9
  | n+1 => step t (fail t n)

theorem bounded (t : ℝ) (ht : 0 ≤ t) (hu : t ≤ 1/81) (n : ℕ) :
    0 ≤ fail t n ∧ fail t n ≤ 8/9 := by
  induction n with
  | zero => norm_num [fail]
  | succ n ih =>
    rw [fail]
    have a := monotone t 0 (fail t n) ht le_rfl ih.1 ih.2
    have b := monotone t (fail t n) (8/9) ht ih.1 ih.2 le_rfl
    unfold step at *
    constructor <;> linarith

theorem gap (q : ℝ) :
    (512/513)*q - step 0 q = 57/32*q*(q-128/171)^2 := by
  unfold step
  ring

theorem decay (n : ℕ) : fail 0 n ≤ (8/9)*(512/513)^n := by
  induction n with
  | zero => norm_num [fail]
  | succ n ih =>
    rw [fail, pow_succ]
    have hn := (bounded 0 le_rfl (by norm_num) n).1
    have hgap := gap (fail 0 n)
    have hp : 0 ≤ 57/32*(fail 0 n)*(fail 0 n-128/171)^2 := by positivity
    linarith

theorem vanishes : Filter.Tendsto (fail 0) Filter.atTop (nhds 0) := by
  apply squeeze_zero (fun n => (bounded 0 le_rfl (by norm_num) n).1) decay
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 512/513) (by norm_num)).const_mul (8/9 : ℝ)

theorem barrier (t : ℝ) (ht : 1/162 ≤ t) (hu : t ≤ 1/81) (n : ℕ) :
    3/4 ≤ fail t n := by
  induction n with
  | zero => norm_num [fail]
  | succ n ih =>
    rw [fail]
    have h0 : 0 ≤ t := by linarith
    apply le_trans _ (monotone t _ _ h0 (by norm_num) ih (bounded t h0 hu n).2)
    unfold step
    linarith

/-- Rare seeds. s² is the probability of a seed and r the fraction of
    one-input sites. The complementary fraction requires two inputs. -/
def fraction (s : ℝ) := (1-3*s)/(3*(1-s))
def mismatch (s t : ℝ) := ((s^2)^3-t)/(1-s^2)^3
def scaled (c u : ℝ) := 2*u^2 - (1+c)*u^3

theorem fraction_bounds (s : ℝ) (hs : 0 < s) (hu : s ≤ 1/3) :
    0 ≤ fraction s ∧ fraction s < 1/3 := by
  have hm : 0 < 1-s := by linarith
  unfold fraction
  constructor <;> field_simp <;> linarith

theorem scaled_recursion (q t s : ℝ) (hs : 0 < s) (hu : s ≤ 1/3) :
    let p := s^2
    let r := fraction s
    (1+s)*(1-p)*(3*(1-r)*q^2 - (2-3*r)*(1-3*p+3*p^2-t)*(q/(1-p))^3) =
      scaled (mismatch s t) ((1+s)*q) := by
  have h1 : 0 < 1-s := by linarith
  have h2 : 0 < 1-s^2 := by nlinarith
  unfold scaled fraction mismatch
  dsimp
  field_simp
  ring

theorem threshold (s t : ℝ) (hs : 0 < s) (hu : s ≤ 1/3) :
    0 < mismatch s t ↔ t < (s^2)^3 := by
  have h2 : 0 < 1-s^2 := by nlinarith
  unfold mismatch
  rw [lt_div_iff₀ (by positivity), zero_mul, sub_pos]

theorem rare_gap (u c : ℝ) :
    u - (1+c)*scaled c u = u*((1+c)*u-1)^2 := by
  unfold scaled
  ring

theorem rare_vanishes (u : ℕ → ℝ) (c : ℝ) (hc : 0 < c)
    (hn : ∀ n, 0 ≤ u n) (h : ∀ n, u (n+1) = scaled c (u n)) :
    Filter.Tendsto u Filter.atTop (nhds 0) := by
  have h1 : 0 < 1+c := by linarith
  have hb (n : ℕ) : u n ≤ u 0 * (1/(1+c))^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hg := rare_gap (u n) c
      rw [h, pow_succ, ← mul_div_assoc, mul_one, ← mul_div_assoc, le_div_iff₀ h1]
      linarith [mul_nonneg (hn n) (sq_nonneg ((1+c)*u n-1))]
  apply squeeze_zero hn hb
  have hq : 1/(1+c) < 1 := by rw [div_lt_iff₀ h1]; linarith
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hq).const_mul (u 0)

theorem rare_barrier (u c : ℝ) (hc : c ≤ 0) (hl : 1 ≤ u) (hu : u ≤ 4/3) :
    1 ≤ scaled c u := by
  have ha : 0 ≤ 1+u-u^2 := by nlinarith
  have hb : 0 ≤ u^3 := by positivity
  unfold scaled
  nlinarith [mul_nonneg (sub_nonneg.mpr hl) ha, mul_nonpos_of_nonpos_of_nonneg hc hb]

theorem rare_retained (u : ℕ → ℝ) (s c : ℝ) (hs : 0 < s) (hu : s ≤ 1/3)
    (hc : c ≤ 0) (h0 : u 0 = (1+s)*(1-s^2)) (hb : ∀ n, u n ≤ 1+s)
    (h : ∀ n, u (n+1) = scaled c (u n)) (n : ℕ) :
    1/(1+s) ≤ u n/(1+s) := by
  suffices hh : 1 ≤ u n from (div_le_div_of_nonneg_right hh (by positivity))
  induction n with
  | zero =>
    rw [h0]
    have hx : 0 < 1-s-s^2 := by nlinarith
    nlinarith [mul_pos hs hx]
  | succ n ih =>
    rw [h]
    exact rare_barrier _ _ hc ih (by linarith [hb n])

theorem rare_examples (p : ℝ) (hp : 0 < p) (hu : p < 1) :
    0 < p^3 ∧ p^3 < p^2 := by
  exact ⟨by positivity, by nlinarith [mul_pos (sq_pos_of_pos hp) (sub_pos.mpr hu)]⟩

/-- A reversible conditional copy on a prepared target. -/
theorem uncopy (phase target : Bool) :
    (phase ^^ (phase ^^ target)) = target := by cases phase <;> cases target <;> rfl

theorem aligned_limit (s q : ℝ) (hs : 0 < s) (hu : s ≤ 1/3)
    (hb : 1 ≤ (1+s)*q)
    (he : scaled (mismatch s ((s^2)^2)) ((1+s)*q) = (1+s)*q) :
    q = (1-s)/(1-2*s^2) := by
  let u := (1+s)*q
  have hup : 1 ≤ u := hb
  have hpos : 0 < u := by linarith
  have hp : 0 < 1-s^2 := by nlinarith
  have ha : 0 < 1-2*s^2 := by nlinarith
  have hc : mismatch s ((s^2)^2) = -(s^2/(1-s^2))^2 := by
    unfold mismatch
    field_simp
    ring
  rw [hc] at he
  change scaled _ u = u at he
  unfold scaled at he
  have hx : (u-1)^2 = (s^2/(1-s^2)*u)^2 := by
    apply mul_left_cancel₀ hpos.ne'
    linear_combination -he
  have hr : u-1 = s^2/(1-s^2)*u := by
    have hh : 0 < s^2/(1-s^2)*u := by positivity
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hx with h | h
    · exact h
    · linarith
  dsimp [u] at hr
  field_simp at hr
  apply (eq_div_iff ha.ne').mpr
  apply mul_left_cancel₀ (show 1+s ≠ 0 by positivity)
  linear_combination hr

theorem illustrative :
    (1-1/31 : ℝ)/(1-2*(1/31)^2) = 930/959 := by norm_num

end
end ClockTriples

#print axioms ClockTriples.advance
#print axioms ClockTriples.recover_left
#print axioms ClockTriples.recover_middle
#print axioms ClockTriples.half_inverse
#print axioms ClockTriples.excluded
#print axioms ClockTriples.aligned_count
#print axioms ClockTriples.aligned_mass
#print axioms ClockTriples.recursion
#print axioms ClockTriples.monotone
#print axioms ClockTriples.bounded
#print axioms ClockTriples.gap
#print axioms ClockTriples.decay
#print axioms ClockTriples.vanishes
#print axioms ClockTriples.barrier
#print axioms ClockTriples.fraction_bounds
#print axioms ClockTriples.scaled_recursion
#print axioms ClockTriples.threshold
#print axioms ClockTriples.rare_gap
#print axioms ClockTriples.rare_vanishes
#print axioms ClockTriples.rare_barrier
#print axioms ClockTriples.rare_retained
#print axioms ClockTriples.rare_examples
#print axioms ClockTriples.uncopy
#print axioms ClockTriples.aligned_limit
#print axioms ClockTriples.illustrative
