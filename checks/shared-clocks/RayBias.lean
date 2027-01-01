import Mathlib

/-! Deterministic steps of the parity argument in CLOCK_RAY_BIAS.md.
The probability space, Fourier argument and exchange of limits are on paper. -/
namespace RayBias
noncomputable section
open Real Finset

theorem fourth_drop (a d : ℝ) :
    2*(d^2)^2 ≤ (a+d)^4+(a-d)^4-2*a^4 := by
  nlinarith [sq_nonneg (a*d)]

theorem exp_gap (t : ℝ) (ht : 0 ≤ t) :
    exp (-t) - (1-t) ∈ Set.Icc (0:ℝ) (t^2/2) := by
  constructor
  · linarith [Real.one_sub_le_exp_neg t]
  · rw [sub_le_iff_le_add, Real.exp_neg, inv_le_iff_one_le_mul₀ (exp_pos t)]
    have hq : 0 ≤ t^2/2 + (1-t) := by nlinarith [sq_nonneg (t-1)]
    have aux := mul_le_mul_of_nonneg_right (Real.quadratic_le_exp_of_nonneg ht) hq
    nlinarith [sq_nonneg (t^2)]

def potential (s e : ℝ) := s * exp (-(e/2))

theorem drift (s e t : ℝ) :
    (1-t/2)*potential s e + (t/2)*potential (-s) e - potential s (e+2*t) =
      -s * exp (-(e/2)) * (exp (-t)-(1-t)) := by
  unfold potential
  rw [show -((e+2*t)/2) = -(e/2)+ -t by ring, exp_add]
  ring

theorem drift_bound (e t : ℝ) (he : 0 ≤ e) (ht : 0 ≤ t) :
    exp (-(e/2)) * (exp (-t)-(1-t)) ∈ Set.Icc (0:ℝ) (t^2/2) := by
  have h := exp_gap t ht
  exact ⟨mul_nonneg (exp_pos _).le h.1,
    (mul_le_of_le_one_left h.1 (Real.exp_le_one_iff.mpr (by linarith))).trans h.2⟩

theorem drift_sum (r q : ℕ → ℝ) (h : ∀ i, 4*r i ≤ q i - q (i+1))
    (m : ℕ) : 4*(∑ i ∈ range m, r i) ≤ q 0 - q m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, mul_add]
    linarith [h m]

theorem retained (e l : ℝ) (he : e ≤ 2) (hl : 0 ≤ l) (hle : l ≤ e) :
    l/2*(1-e/4) ≤ (1-(e-l)/4)*(1-exp (-(l/2))) := by
  have ha := (exp_gap (l/2) (by linarith)).2
  have hb : 0 ≤ 1-(e-l)/4 := by linarith
  have hc : 0 ≤ l^2*(e-l) := mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hle)
  nlinarith [mul_nonneg hb (sub_nonneg.mpr ha)]

theorem lower (n bias e2 q qe : ℝ) (hn : 4 ≤ n)
    (he : e2 = 4/9 + 16/(45*n)) (hq : q = 4/(5*n))
    (hqe : qe = 8/(15*n) + 64/(105*n^2))
    (hb : (2/3-e2/4)/(4*n) - q/8 - qe/32 ≤ bias) :
    1/(84*n) ≤ bias := by
  apply le_trans _ hb
  rw [he,hq,hqe]
  have hn' : 0 < n := by linarith
  field_simp
  linarith

theorem loss_power (x y : ℝ) (hy : 0 ≤ y) (hxy : y ≤ x) (k : ℕ) :
    (k+1:ℝ)*(x-y)*y^k ≤ x^(k+1) - y^(k+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 := mul_le_mul_of_nonneg_right ih hy
    have h2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy hxy (k+1))
      (sub_nonneg.mpr hxy)
    push_cast
    rw [pow_succ x (k+1), pow_succ y (k+1)]
    rw [pow_succ y k] at *
    nlinarith

theorem path_budget (b : ℕ → ℝ) (h : ∀ i, b (i+1) ≤ b i)
    (hb : ∀ i, 0 ≤ b i) (m k : ℕ) :
    (k+1:ℝ)*(∑ i ∈ range m, (b i-b (i+1))*b (i+1)^k)
      ≤ b 0^(k+1) - b m^(k+1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, mul_add]
    have step := loss_power (b m) (b (m+1)) (hb (m+1)) (h m) k
    linarith

theorem incidence {ι κ : Type} [Fintype ι] [Fintype κ]
    (x : ι → ℝ) (b c : ι → κ → ℝ) (u v : ℝ) (hu : 0 ≤ u)
    (cols : ∀ j, ∑ i, (b i j)^2 ≤ u)
    (rows : ∀ i, ∑ j, (c i j)^2 ≤ v) :
    ∑ j, (∑ i, b i j * (c i j * x i))^2 ≤ u*v*∑ i, (x i)^2 := by
  calc
    _ ≤ ∑ j, u*(∑ i, (c i j * x i)^2) := by
      apply Finset.sum_le_sum
      intro j _
      exact (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => b i j)
        (fun i => c i j * x i)).trans (mul_le_mul_of_nonneg_right (cols j)
          (Finset.sum_nonneg fun i _ => sq_nonneg _))
    _ = u * ∑ i, (∑ j, (c i j)^2)*(x i)^2 := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      simp only [mul_pow, Finset.sum_mul]
    _ ≤ _ := by
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ hu
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (rows i) (sq_nonneg _)

theorem cube_cost (up down k a w : ℝ) (hu : up^2 ≤ (k+1)*a*w)
    (hd : down^2 ≤ k*a*w) : (up+down)^2 ≤ (4*k+2)*a*w := by
  nlinarith [sq_nonneg (up-down)]

theorem tail_ratio (k : ℝ) (hk : 2 ≤ k) :
    (4*(k+1)+2) ≤ 2*(k+1)*(4*k+2)/4 := by nlinarith

theorem upper (n bias retainedE : ℝ) (hn : 0 < n)
    (hr : n*retainedE ≤ 1/3+1+2/9)
    (hd : bias ≤ retainedE/2 + 1/(5*n)) :
    bias ≤ 44/(45*n) := by
  apply le_trans hd
  field_simp
  linarith

theorem restart (a d m : ℝ) (ha : 0 ≤ a) (hu : a ≤ 6/7)
    (hd : 0 ≤ d) (hm : m ≤ 7*d) : a*m + d ≤ 7*d := by
  nlinarith [mul_le_mul_of_nonneg_left hm ha, mul_le_mul_of_nonneg_right hu hd]

theorem comparison :
    7*((1:ℝ)/(6*16)-1/(45*16^2))^8 < 1/10^15 ∧
    37/100000 < (1:ℝ)/(168*16) := by
  norm_num

theorem window (n v w : ℝ) (hn : 0 < n) (hv : v ≤ 8*n^2*(v-w)) :
    w ≤ (1-1/(8*n^2))*v := by
  field_simp
  linarith

theorem finite_bias (n early late q : ℝ) (hn : 0 < n)
    (hb : 1/(84*n) ≤ late) (hq : q ≤ 1/(504*n) + 1/(2*504*n))
    (he : late-early ≤ 2*q) : 1/(168*n) ≤ early := by
  have h : 1/(168*n) = 1/(84*n) - 2*(1/(504*n)+1/(2*504*n)) := by
    field_simp
    ring
  linarith

theorem repeated (u v n : ℝ) (hn : 0 < n) (h : 1/(168*n) ≤ u-v)
    (ht : 0 < u+v) (hb : u+v ≤ 1/3) :
    1/(56*n) ≤ (u-v)/(u+v) := by
  rw [le_div_iff₀ ht]
  apply le_trans _ h
  field_simp
  linarith

end
end RayBias
