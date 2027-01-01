import Mathlib

/-! Finite certificates for CLOCK_RAY_COLONY.md. The packet model, expectation
reduction and stopping arguments are in the accompanying research note. -/
namespace RayColony

/-- Integer potential, used only on counts 0 through 16. -/
def V (d : ℕ) : ℕ := 99 * 2^16 + 3^d * 2^(16-d)

def stepOK (d b : ℕ) : Prop :=
  let up := V (min 16 (d+1)) - V d
  let down := V d - V (d-1)
  1600*3200*(16000*(16-d)+16001*d)*V d +
    (1600*16000*(16-d)+3199*b*8*16001)*up ≤
    8*16*16000*640001*V d +
    (1600*16001*d+3199*b*47*16000)*down

instance (d b : ℕ) : Decidable (stepOK d b) := by unfold stepOK; infer_instance

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
theorem all_counts : ∀ d : Fin 17,
    V 0 ≤ V d.val ∧ V d.val < 8 * V 0 ∧ V (d.val-1) ≤ V d.val ∧
    (if d.val = 0 ∨ d.val = 16 then stepOK d.val 0
     else ∀ b : Fin 8, stepOK d.val (b.val+1)) := by
  decide +kernel

theorem clock_size : 80895*256 = (20709120:ℕ) := by decide

noncomputable section

theorem power (amp : ℝ) (ha : 974/1000 ≤ amp) : 94/100 ≤ amp^2 := by
  nlinarith [sq_nonneg (amp-974/1000)]

theorem projection (x y : ℝ) (hx : |x| ≤ 104/1000) (hy : |y| ≤ 192/1000) :
    974/1000 ≤ Real.cos x * Real.cos y := by
  have h1 : 994/1000 ≤ Real.cos x := by
    have := sq_le_sq.mpr (hx.trans (le_abs_self _))
    nlinarith [@Real.one_sub_sq_div_two_le_cos x]
  have h2 : 981/1000 ≤ Real.cos y := by
    have := sq_le_sq.mpr (hy.trans (le_abs_self _))
    nlinarith [@Real.one_sub_sq_div_two_le_cos y]
  nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)]

theorem dim_port (x : ℝ) (hx : |x| ≤ 104/1000) :
    Real.sin x ^ 2 ≤ 2/100 := by
  have h := (@Real.abs_sin_le_abs x).trans hx
  have hh := sq_le_sq.mpr (h.trans (le_abs_self _))
  linarith

theorem budget (dark costly : ℝ) (hd : dark ≤ 1/20) (hc : costly ≤ 1/8) :
    67584 < 80895*(94/100)*((31/32)*(1-dark) - (7/32)*costly) := by linarith

theorem private_failure : (32000:ℝ)/256 + 80895*(3/4) < 67584 := by norm_num

theorem gain (j : ℝ) (hj : 94/100 ≤ j) :
    1 ≤ (3199/3200) *
      (1 + j/512 * (8*(41/40-1) + (40/41-1))) := by linarith

theorem neutral (j : ℝ) :
    1 + j/512 * (8*(1/8-1) + (8-1)) = 1 := by ring

theorem killed_step (j x y : ℝ) (hj : 94/100 ≤ j) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x-y ≤ (3199/3200) *
      ((1-9*j/512)*(x-y) + 8*j/512*(41/40*x-y/8) + j/512*(40/41*x-8*y)) := by
  have h := mul_le_mul_of_nonneg_right (gain j hj) hx
  linarith

theorem initial : (41/40 - 1/8 : ℝ) > (606/1000)*(41/40)^16 := by norm_num

theorem takeover (wins alive : ℝ) (h : 606/1000 ≤ wins + alive)
    (ha : alive ≤ 1/1000) : 3/5 < wins := by linarith

theorem iterate (W : ℕ → ℝ) (r : ℝ) (hr : 0 ≤ r) (w : W 0 ≤ 8)
    (h : ∀ i, W (i+1) ≤ r*W i) (n : ℕ) : W n ≤ 8*r^n := by
  induction n with
  | zero => simpa using w
  | succ n ih =>
    exact (h n).trans ((mul_le_mul_of_nonneg_left ih hr).trans_eq (by rw [pow_succ]; ring))

theorem exponential_bound (x a : ℝ) (hx : 0 ≤ x) (ha : x ≤ 1-a) (n : ℕ) :
    x^n ≤ Real.exp (-(n:ℝ)*a) := by
  have h : x ≤ Real.exp (-a) := by linarith [Real.add_one_le_exp (-a)]
  rw [neg_mul, ← mul_neg, Real.exp_nat_mul]
  exact pow_le_pow_left₀ hx h n

theorem survivor_limit (n : ℕ) (hn : 32000 ≤ n) :
    (3199/3200:ℝ)^n < 1/1000 := by
  have h := exponential_bound (3199/3200) (1/3200) (by norm_num) (by norm_num) n
  have hn' : (32000:ℝ) ≤ n := by exact_mod_cast hn
  have k : (1000:ℝ) < Real.exp 10 := by
    rw [show (10:ℝ) = (10:ℕ)* (1:ℝ) by norm_num, Real.exp_nat_mul]
    exact lt_trans (by norm_num : (1000:ℝ) < 2^10)
      (pow_lt_pow_left₀ Real.exp_one_gt_two (by norm_num) (by decide))
  apply h.trans_lt
  apply lt_of_le_of_lt (Real.exp_le_exp.mpr (show -(n:ℝ)*(1/3200) ≤ -10 by linarith))
  rw [Real.exp_neg, ← one_div]
  exact one_div_lt_one_div_of_lt (by norm_num) k

theorem tail_limit (m : ℕ) (hm : 1035456 ≤ m) :
    8*((640001/640000:ℝ)^20 / (16001/16000))^m < 1/10^12 := by
  have h := exponential_bound ((640001/640000)^20/(16001/16000)) (1/33000)
    (by positivity) (by norm_num) m
  have hm' : (1035456:ℝ) ≤ m := by exact_mod_cast hm
  have k : (8:ℝ)*10^12 < Real.exp 31 := by
    rw [show (31:ℝ) = (31:ℕ)* (1:ℝ) by norm_num, Real.exp_nat_mul]
    exact lt_trans (by norm_num : (8:ℝ)*10^12 < (27/10)^31)
      (pow_lt_pow_left₀ (by linarith [Real.exp_one_gt_d9]) (by norm_num) (by decide))
  have j := h.trans (Real.exp_le_exp.mpr (show -(m:ℝ)*(1/33000) ≤ -31 by linarith))
  rw [Real.exp_neg] at j
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left j (by norm_num : (0:ℝ) ≤ 8))
  rw [← div_eq_mul_inv, div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith

/-- Expected descent of 1200*d plus 2000 for the fully dim ring. -/
def descentOK (d b : ℕ) : Prop :=
  let u := if d = 15 then 3200 else 1200
  let v := if d = 16 then 3200 else 1200
  3200*16*1600 + u*((16-d)*1600+3199*b*8) ≤ v*(d*1600+3199*b*47)

instance (d b : ℕ) : Decidable (descentOK d b) := by unfold descentOK; infer_instance

set_option maxRecDepth 8000 in
theorem to_bright : descentOK 16 0 ∧ ∀ i : Fin 15, ∀ j : Fin 8,
    descentOK (i.val+1) (j.val+1) := by decide +kernel

theorem bright_drift (j : ℝ) (hj : 94/100 ≤ j) :
    16 < 5000/4 * (j * 7/512) := by linarith

set_option maxRecDepth 12000 in
theorem no_flip_window : (1/5:ℝ) < (3199/3200)^5000 := by
  have h : (969/1000:ℝ) ≤ (3199/3200)^100 := by norm_num
  rw [show (5000:ℕ) = 100*50 by decide, pow_mul]
  have hl : (1/5:ℝ) < (969/1000)^50 := by norm_num
  exact hl.trans_le (pow_le_pow_left₀ (by norm_num) h 50)

theorem block_tail : (1- (1/2)*(1/5)*(3/4):ℝ)^128 < 1/20000 := by norm_num

theorem late_failure : (25000:ℝ) + (80895-25000)*(3/4) < 67584 := by norm_num

theorem early_loss : 98/100 ≤ (3199/3200:ℝ)*(1-9/512) ∧
    1/550 ≤ (3199/3200:ℝ)*(94/100)/512 ∧
    (1/2:ℝ) < (98/100)^31 ∧ (1/40:ℝ) < 32*(1/2)*(1/550)-1/10^12 := by
  norm_num

theorem among_senders (high total : ℝ) (hh : high < 1/20000)
    (ht : 1/40 < total) : high/total < 1/500 := by
  apply (div_lt_iff₀ (by linarith : 0 < total)).mpr
  linarith

theorem orientation_budget :
    (20709120:ℝ)*(1/640000-(1/20)*(1/16000-(1/16000)^2/2)) < -32 := by
  norm_num

end
end RayColony
