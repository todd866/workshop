import ActionTicks

namespace ActionSteer
open Real Finset

-- Angles specify real unit vectors in the plus, minus basis.
noncomputable def pulse (a x : ℝ) := 2*a-x
noncomputable def fee (a x : ℝ) := sin (x-a)^2

theorem projector (a x : ℝ) :
    cos (pulse a x) = cos x + 2*sin (x-a)*sin a ∧
    sin (pulse a x) = sin x - 2*sin (x-a)*cos a := by
  unfold pulse
  rw [cos_sub, sin_sub, sin_sub, cos_two_mul, sin_two_mul]
  constructor
  · linear_combination 2*cos x * sin_sq_add_cos_sq a
  · ring

theorem chord (a x : ℝ) :
    (cos (pulse a x)-cos x)^2 + (sin (pulse a x)-sin x)^2 = 4*fee a x := by
  rw [(projector a x).1, (projector a x).2]
  unfold fee
  linear_combination 4*sin (x-a)^2 * sin_sq_add_cos_sq a

noncomputable def path (d x : ℝ) : ℕ → ℝ
  | 0 => x
  | j+1 => pulse ((j+1/2:ℝ)*d) (path d x j)

theorem route (d x : ℝ) (j : ℕ) :
    path d x j = j*d+(-1:ℝ)^j*x := by
  induction j with
  | zero => simp [path]
  | succ j ih => rw [path, ih, pulse, pow_succ, Nat.cast_succ]; ring

theorem swap (m : ℕ) (hm : Odd m) (x : ℝ) :
    path (π/(2*m)) x m = π/2-x := by
  have hp := hm.pos
  rw [route, hm.neg_one_pow]
  field_simp
  ring

theorem blankCost (d : ℝ) (m : ℕ) :
    (∑ j ∈ range m, fee ((j+1/2:ℝ)*d) (path d 0 j)) = m*sin (d/2)^2 := by
  simp_rw [route, fee, mul_zero, add_zero,
    show ∀ j : ℕ, (j:ℝ)*d-(j+1/2:ℝ)*d = -(d/2) by intro j; ring, sin_neg, neg_sq]
  simp

theorem smallCost (m : ℕ) (hm : 0 < m) :
    (m:ℝ)*sin ((π/(2*m))/2)^2 ≤ π^2/(16*m) := by
  let a := π/(2*m)/2
  have ha : 0 < a := by unfold a; positivity
  have hb : a < π := by
    have h : (1:ℝ) ≤ m := by exact_mod_cast hm
    unfold a
    field_simp
    nlinarith [Real.pi_pos]
  calc
    _ ≤ (m:ℝ)*a^2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (sin_pos_of_pos_of_lt_pi ha hb).le (sin_le ha.le) 2) (by positivity)
    _ = _ := by unfold a; field_simp; norm_num

theorem unknown (a x : ℝ) : fee a x + fee a (x+π/2) = 1 := by
  rw [fee, fee, show x+π/2-a = x-a+π/2 by ring, sin_add_pi_div_two]
  exact sin_sq_add_cos_sq _

theorem travel (f : ℕ → ℝ) (m : ℕ) :
    (f m - f 0)^2 ≤ m * ∑ j ∈ range m, (f (j+1)-f j)^2 := by
  simpa only [one_mul, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one, sum_range_sub] using sum_mul_sq_le_sq_mul_sq (range m)
    (fun _ => (1:ℝ)) (fun j => f (j+1)-f j)

theorem lower (m : ℕ) (x a : ℕ → ℝ) (start : x 0 = 0) (stop : x m = π/2)
    (step : ∀ j < m, x (j+1) = pulse (a j) (x j)) :
    1 ≤ 2*m*∑ j ∈ range m, fee (a j) (x j) := by
  have v := add_le_add (travel (fun j => cos (x j)) m) (travel (fun j => sin (x j)) m)
  simp only [start, stop, cos_pi_div_two, cos_zero, sin_pi_div_two, sin_zero,
    ← mul_add, ← sum_add_distrib] at v
  have e : (∑ j ∈ range m, ((cos (x (j+1))-cos (x j))^2 +
      (sin (x (j+1))-sin (x j))^2)) = 4 * ∑ j ∈ range m, fee (a j) (x j) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro j hj
    rw [step j (mem_range.mp hj), chord]
  rw [e] at v
  linarith

-- All costs below are mean energy integrated over the write, divided by πℏ.
theorem shared {ι : Type} [Fintype ι] {z : ℂ} {m : ℕ}
    (hm : 0 < m) (hz : IsPrimitiveRoot z m)
    (p : ι → ℝ) (k : ι → ℕ) (hp : ∀ i, 0 ≤ p i)
    (ok : ActionTicks.Perfect m z p k)
    (n W B : ℝ) (work : n ≤ 2*m*W)
    (budget : W + 2*(∑ i, p i*(k i:ℝ)) ≤ B) :
    2*n ≤ (B+1)^2 := by
  have e := ActionTicks.lower hm hz p k hp ok
  have h : W + m ≤ B+1 := by linarith
  have hn : 0 ≤ (m:ℝ) := by positivity
  nlinarith [sq_nonneg (B+1-2*m), mul_le_mul_of_nonneg_left h hn]

theorem own (n m W B : ℝ) (hn : 0 ≤ n) (hm : 1 ≤ m) (work : n ≤ 2*m*W)
    (budget : W+n*(m-1) ≤ B) : n ≤ 2*B := by
  by_contra! h
  have e := mul_lt_mul_of_pos_left h (show 0 < m by linarith)
  nlinarith [mul_le_mul_of_nonneg_left budget (show 0 ≤ m by linarith),
    mul_nonneg hn (sq_nonneg (m-1)), mul_nonneg hn (sub_nonneg.mpr hm)]

theorem family (m : ℕ) (hm : 0 < m) :
    (m:ℝ)^2*(m*sin ((π/(2*m))/2)^2) + (m-1:ℝ) ≤
      (1+π^2/16)*m-1 := by
  have v := mul_le_mul_of_nonneg_left (smallCost m hm) (sq_nonneg (m:ℝ))
  have eq : (m:ℝ)^2*(π^2/(16*m)) = π^2/16*m := by field_simp
  rw [eq] at v
  linarith

-- At most d writers per independent timing device, with g such devices.
theorem fanout (n m d g W B : ℝ) (hn : 0 ≤ n) (hm : 1 ≤ m) (hd : 1 ≤ d)
    (links : n ≤ d*g) (work : n ≤ 2*m*W) (budget : W+g*(m-1) ≤ B) :
    n ≤ 2*d*B := by
  rw [mul_assoc]
  apply own n m (d*W) (d*B) hn hm
  · have hw : 0 ≤ W := nonneg_of_mul_nonneg_right (hn.trans work) (by linarith)
    nlinarith [mul_nonneg (sub_nonneg.mpr hd) (mul_nonneg (by linarith : 0 ≤ m) hw)]
  · linarith [mul_le_mul_of_nonneg_right links (sub_nonneg.mpr hm),
      mul_le_mul_of_nonneg_left budget (by linarith : 0 ≤ d)]

theorem shell {R N M U : ℝ} (s : ActionShell.Shell R N M U)
    (f w h d B n : ℝ) (hr : R = 3*M) (fast : w*R = N)
    (hd : 0 ≤ d) (hh : 0 < h) (hw : 0 < w)
    (bound : n ≤ 2*d*B) (budget : π*h*w*B ≤ f*M) :
    π*h*n ≤ 2*d*f*N*R^2 := by
  have eq := ActionShell.areaRatio s f w hr fast
  rw [ActionPeriod.factor] at eq
  have hp := s.radius
  field_simp at eq
  apply le_of_mul_le_mul_right _ hw
  linarith only [mul_le_mul_of_nonneg_left bound (by positivity : 0 ≤ π*h*w),
    mul_le_mul_of_nonneg_left budget hd, congrArg (fun x : ℝ => d*x) eq]

theorem sharpFanout (n m d g W B : ℝ) (hn : 0 ≤ n) (hm : 1 ≤ m) (hd : 1 ≤ d)
    (links : n ≤ d*g) (work : n ≤ 2*m*W) (budget : W+g*(m-1) ≤ B) :
    2*d*n^2 ≤ (d*B+n)^2 := by
  have h : d*W+n*m ≤ d*B+n := by
    linarith [mul_le_mul_of_nonneg_right links (sub_nonneg.mpr hm),
      mul_le_mul_of_nonneg_left budget (by linarith : 0 ≤ d)]
  have hm0 : 0 ≤ m := by linarith
  have hd0 : 0 ≤ d := by linarith
  linarith only [sq_nonneg (d*B+n-2*n*m),
    mul_le_mul_of_nonneg_left h (mul_nonneg hn hm0),
    mul_le_mul_of_nonneg_left work (mul_nonneg hd0 hn)]
end ActionSteer
