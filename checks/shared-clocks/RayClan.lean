import Mathlib

/-! Algebra and stopped crossing estimates for the finite clock contest.
All probability inputs are explicit inequalities. See CLOCK_RAY_CLAN.md. -/
namespace RayClan

theorem average_defect {ι : Type} (s : Finset ι) (h : ι → ℝ) (x : ℝ)
    (hx : ∑ i ∈ s, h i = (s.card : ℝ) * x) (c b : ℝ) :
    (∑ i ∈ s, (c + b * h i) * h i) =
      (s.card : ℝ) * (c + b*x) * x + b * ∑ i ∈ s, (h i - x)^2 := by
  have aux (i : ι) : (c + b*h i)*h i =
      b*(h i - x)^2 + (c + 2*b*x)*h i - b*x^2 := by ring
  simp only [aux, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, hx, Finset.sum_const, nsmul_eq_mul]
  ring

theorem alignment (w h v b f : ℝ) (hb : 0 ≤ b) (hv : 0 ≤ v) (hf : 0 < f)
    (hw : f*w = f*h + b*v) : h ≤ w := by
  apply le_of_mul_le_mul_left _ hf
  nlinarith [mul_nonneg hb hv]

noncomputable def gain (k h w r s : ℝ) :=
  (k*(k-1)*h + 2*(k-1)*(2*r-1)*w + 2*s)/(k*(k+1))

theorem birth_defect (k h w r s : ℝ) (hk : 1 ≤ k) (hh : h ≤ 1)
    (hw : h ≤ w) (hr : 1-1/65536 ≤ r) (hu : r ≤ 1)
    (hs : 1-2/65536 ≤ s) : h - gain k h w r s ≤ 4/(65536*(k+1)) := by
  have pk : 0 < k := by linarith
  have e : 0 ≤ 2*r-1 := by linarith
  have z : (2*r-1)*w ≥ h-2/65536 := by
    nlinarith [mul_nonneg e (sub_nonneg.mpr hw),
      mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hh)]
  unfold gain
  field_simp
  nlinarith [mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr z)]

theorem from_zero (k w r s : ℝ) (hk : 1 ≤ k) (hw : 0 ≤ w) (hr : 1/2 ≤ r)
    (hs : 0 < s) : 0 < gain k 0 w r s := by
  have : 0 ≤ 2*r-1 := by linarith
  have : 0 ≤ k-1 := by linarith
  unfold gain
  simp only [mul_zero, zero_add]
  positivity

theorem odds (a c t q h : ℝ) (ha : a ≤ 0.273046875)
    (hc : 0.2672404296875 ≤ c) (ht : 9/10 ≤ t) (hq : 1/2 ≤ q)
    (hh : 4/5 ≤ h) : a ≤ 49/50 * (c + 27/800*t*q*h) := by
  have l : 9/10*(1/2:ℝ) ≤ t*q := mul_le_mul ht hq (by norm_num) (by linarith)
  have m := mul_le_mul l hh (by norm_num) (by linarith)
  linarith

theorem visits (u : ℕ → ℝ) (n : ℕ) (p : ℝ) (hp : 0 ≤ p) (hu : u n = 0)
    (step : ∀ k, 1 ≤ k → k < n → u k ≤ p + 49/50*u (k+1))
    (k : ℕ) (hk : 1 ≤ k) (hn : k ≤ n) : u k ≤ 50*p := by
  suffices aux : ∀ j i : ℕ, 1 ≤ i → i+j = n → u i ≤ 50*p from
    aux (n-k) k hk (by omega)
  intro j
  induction j with
  | zero =>
    intro i _ hi
    rw [show i = n by omega, hu]
    linarith
  | succ j ih =>
    intro i hi hij
    linarith [step i hi (by omega), ih (i+1) (by omega) (by omega)]

theorem harmonic (n : ℕ) :
    (∑ i ∈ Finset.range n, 1 / ((i:ℝ) + 2)) ≤ Real.log ((n:ℝ)+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ]
    have h := Real.one_sub_inv_le_log_of_pos
      (show 0 < ((n:ℝ)+2)/(n+1) by positivity)
    rw [Real.log_div (by positivity) (by positivity), inv_div] at h
    rw [show (n:ℝ)+1+1 = n+2 by ring]
    have he : 1 - ((n:ℝ)+1)/(n+2) = 1/(n+2) := by field_simp; ring
    linarith

theorem million : Real.log 1000000 < 14 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have he := Real.exp_one_gt_d9
  have hr : Real.exp 14 = Real.exp 1 ^ (14:ℕ) := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [hr]
  exact lt_trans (b := (2.71:ℝ) ^ (14:ℕ)) (by norm_num)
    (pow_lt_pow_left₀ (by linarith) (by norm_num) (by norm_num))

theorem budget (p : ℝ) (hp : 0 ≤ p) (u : ℕ → ℝ)
    (h : ∀ k, 1 ≤ k → k ≤ 1000000 → u k ≤ 50*p) :
    (∑ i ∈ Finset.range 999999, u (i+1) * (4/(65536*((i:ℝ)+2)))) ≤
      50*p*4*14/65536 := by
  have hl := harmonic 999999
  rw [show ((999999:ℕ):ℝ)+1 = 1000000 by norm_num] at hl
  calc
    _ ≤ ∑ i ∈ Finset.range 999999, (50*p*4/65536) * (1/((i:ℝ)+2)) := by
      apply Finset.sum_le_sum
      intro i hi
      have hi' := Finset.mem_range.mp hi
      convert mul_le_mul_of_nonneg_right (h (i+1) (by omega) (by omega))
        (show 0 ≤ (4:ℝ)/(65536*(i+2)) by positivity) using 1
      field_simp
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      convert mul_le_mul_of_nonneg_left (hl.trans million.le)
        (show 0 ≤ 50*p*4/65536 by positivity) using 1
      ring

theorem information (m score logZ info : ℝ) (h1 : (4/5)*m ≤ score)
    (h2 : logZ ≤ 16/25*m) (h3 : 8/5 * score - logZ ≤ info) :
    16/25*m ≤ info := by linarith

theorem established (p bad u : ℝ) (h1 : 1-p ≤ 103/100*u) (h2 : u ≤ 50*p)
    (hd : bad/5 ≤ 50*p*4*14/65536) : 1/67 < p - bad := by
  linarith

theorem unrestricted (u : ℕ → ℝ) (n : ℕ) (h0 : u 0 ≤ 1)
    (hr : ∀ i, i < n → u (i+1) ≤ 497/500*u i) :
    u n ≤ (497/500)^n := by
  induction n with
  | zero => simpa using h0
  | succ n ih =>
    rw [pow_succ']
    exact (hr n (by omega)).trans (mul_le_mul_of_nonneg_left
      (ih fun i hi => hr i (by omega)) (by norm_num))
end RayClan
