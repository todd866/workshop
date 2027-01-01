import Mathlib

/-! Finite founding in KIT_SEED.md. The drift and finite-horizon bound
are scalar statements. The rare population limit is proved in the note. -/
namespace KitSeed
noncomputable section

def pot (m : ℝ) := m^2 + 25/3*m
def risk (k : ℝ) := 121/322 * (1-k)^2
def gain (k : ℝ) := (1-k)^2 * (1-5/(8*k))

theorem pool_lower {k s : ℝ} (hk : k ≤ 1) (hs : 0 ≤ s) (hs' : s ≤ 1) :
    115/2 ≤ 140 + (55/2 - 110*k)*s := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hk) hs]

theorem pair_chance {k s : ℝ} (hk : k ≤ 1) (hs : 0 ≤ s) (hs' : s ≤ 1) :
    (55*(1-k)*s)^2 / ((140+55/2*s)*(140+(55/2-110*k)*s)) ≤ risk k * s^2 := by
  have ha : (140:ℝ) ≤ 140+55/2*s := by linarith
  have hb := pool_lower hk hs hs'
  have hd := mul_le_mul ha hb (by norm_num) (by linarith)
  apply (div_le_iff₀ (by linarith : (0:ℝ) < (140+55/2*s)*(140+(55/2-110*k)*s))).mpr
  unfold risk
  nlinarith only [mul_le_mul_of_nonneg_left hd (show 0 ≤ (1-k)^2*s^2 by positivity)]

/-- Mixed slots increase or decrease by one if the new and departing
types differ in mixed status. The two draws are independent. -/
theorem drift {m s p : ℝ} (hm : 0 ≤ m) (hs : 0 ≤ s) (hp : 0 ≤ p)
    (hr : p ≤ 11/14*s) :
    p*(1-s)*(pot (m+1)-pot m) + s*(1-p)*(pot (m-1)-pot m) ≤ -(3/7)*m*s := by
  unfold pot
  nlinarith only [mul_le_mul_of_nonneg_left hr (show 0 ≤ 2*m+28/3 by positivity),
    mul_nonneg hs hp]

theorem one_step {n m k hit change : ℝ} (hn : 0 < n)
    (hh : hit ≤ risk k*(m/n)^2) (hd : change ≤ -(3/7)*m*(m/n)) :
    hit + (7/3*risk k/n)*change ≤ 0 := by
  have hc : 0 ≤ 7/3*risk k/n := by unfold risk; positivity
  calc
    _ ≤ risk k*(m/n)^2 + (7/3*risk k/n)*(-(3/7)*m*(m/n)) :=
      add_le_add hh (mul_le_mul_of_nonneg_left hd hc)
    _ = 0 := by ring

/-- Apply to cumulative hit probability and expected residual potential
on paths that have yet to hit. -/
theorem finite_bound (H V : ℕ → ℝ) (hzero : H 0 = 0)
    (hn : ∀ i, 0 ≤ V i) (hs : ∀ i, H (i+1) + V (i+1) ≤ H i + V i) (t : ℕ) :
    H t ≤ V 0 := by
  have h : H t + V t ≤ V 0 := by
    induction t with
    | zero => simp [hzero]
    | succ i ih => exact (hs i).trans ih
  linarith [hn t]

theorem retained_advantage (k : ℝ) : 1 < 8/5*k ↔ 5/8 < k := by
  constructor <;> intro h <;> linarith

theorem exponential_drift {b d r : ℝ} (hr : 0 < r) (hr' : r ≤ 1)
    (h : d ≤ r*b) : b*(r-1) + d*(1/r-1) ≤ 0 := by
  apply (mul_le_mul_iff_left₀ hr).mp
  field_simp
  nlinarith [mul_nonneg (sub_nonneg.mpr hr') (sub_nonneg.mpr h)]

theorem geometric_factor : (55/140:ℝ)^2 / (2*(1-11/14)) = 121/336 := by norm_num

theorem root_value : 16*((5 + Real.sqrt 345)/32)^2 =
    5*((5 + Real.sqrt 345)/32) + 5 := by
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 345 by norm_num)]

theorem optimum {a k : ℝ} (ha : 0 < a) (ha' : a < 1) (hk : 0 < k)
    (hk' : k ≤ 1) (hne : k ≠ a) (hr : 16*a^2 = 5*a+5) :
    gain k < gain a := by
  have hb : 0 < 5-8*a^2*k := by
    nlinarith [mul_le_mul_of_nonneg_left hk' (sq_nonneg a)]
  have hi : 8*a^2*k*(gain a - gain k) = (a-k)^2*(5-8*a^2*k) := by
    unfold gain
    field_simp
    linear_combination (a-k)*(a-1)*k * hr
  have hp := mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm hne))) hb
  rw [← hi] at hp
  exact sub_pos.mp (pos_of_mul_pos_right hp (by positivity))

theorem large_root_bound {k : ℝ} (hk : 5/8 ≤ k) :
    (225-160:ℝ)*(160-110)*160*(160-224*k) <
    (224-160)*(160-140)*(160-110*k)^2 := by
  nlinarith [sq_nonneg (k-5/8)]

/-- Up and down probabilities for the count of JJ slots. At k=9/10
the retained term alone suffices below 10 percent. -/
theorem bias {x s a : ℝ} (hx : 0 ≤ x) (hsmall : x ≤ 1/10)
    (hs : 0 ≤ s) (hm : x+s ≤ 1)
    (ha : 224*(9/10)*x ≤ (140+84*x+55/2*s)*a) :
    x*(1-a) ≤ (3463/4032)*(a*(1-x)) := by
  have hz : 0 < 140+84*x+55/2*s := by linarith
  have hp : 0 ≤ a := nonneg_of_mul_nonneg_right (by linarith : 0 ≤ (140+84*x+55/2*s)*a) hz
  have hmax : 140+84*x+55/2*s ≤ 3463/20 := by linarith
  nlinarith [mul_le_mul_of_nonneg_right hmax hp, mul_nonneg hx hp]

theorem paired_step {x s a : ℝ} (hx : 0 ≤ x) (hsmall : x ≤ 1/10)
    (hs : 0 ≤ s) (hm : x+s ≤ 1)
    (ha : 224*(9/10)*x ≤ (140+84*x+55/2*s)*a) :
    a*(1-x)*(3463/4032-1) + x*(1-a)*(1/(3463/4032)-1) ≤ 0 :=
  exponential_drift (by norm_num) (by norm_num) (bias hx hsmall hs hm ha)

/-- For a stopped potential, eventual absorption and the supermartingale
inequality bound the limiting probability of extinction. -/
theorem paired_lower (V : ℕ → ℝ) {success : ℝ}
    (hzero : V 0 = 3463/4032) (hstep : ∀ i, V (i+1) ≤ V i)
    (habs : ∀ ε : ℝ, 0 < ε → ∃ i, 1-success ≤ V i + ε) :
    569/4032 ≤ success := by
  have h : ∀ i, V i ≤ V 0 := by
    intro i
    induction i with
    | zero => exact le_rfl
    | succ n ih => exact (hstep n).trans ih
  by_contra! hbad
  obtain ⟨i,hi⟩ := habs ((569/4032-success)/2) (by linarith)
  linarith [h i]

theorem isolated_upper (H V : ℕ → ℝ) (hzero : H 0 = 0)
    (hn : ∀ i, 0 ≤ V i) (hs : ∀ i, H (i+1) + V (i+1) ≤ H i + V i)
    (hv : V 0 = 7/3*risk (9/10)/40000*pot 2) (t : ℕ) :
    H t ≤ 3751/828000000 := by
  have h := finite_bound H V hzero hn hs t
  rw [hv] at h
  norm_num [risk,pot] at h
  exact h

theorem founder_gap {paired isolated : ℝ} (hp : 569/4032 ≤ paired)
    (hi : isolated ≤ 3751/828000000) : 31000*isolated < paired := by linarith

end
end KitSeed
