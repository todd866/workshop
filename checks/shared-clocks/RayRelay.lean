import Mathlib

/- Discounted growth in locally released patches. This file proves the
   algebraic and asymptotic comparison steps. The finite transition sums
   are checked separately, and the branching argument is in the note. -/
namespace RayRelay
open Filter Topology
noncomputable section

/-- One event has a local time interval. The number of labels is finite. -/
structure Outcome (ι : Type) where
  probability : ℝ
  lo : ℝ
  hi : ℝ
  children : List ι

def childWeight {ι : Type} (v : ι → ℝ) (e : Outcome ι) : ℝ :=
  (e.children.map v).sum

theorem earliest {ι : Type} (e : Outcome ι) (s t : ℝ) (v : ι → ℝ)
    (hs : 0 ≤ s) (hp : 0 ≤ e.probability) (hc : 0 ≤ childWeight v e)
    (ht : e.lo ≤ t) :
    e.probability * Real.exp (-s*t) * childWeight v e ≤
    e.probability * Real.exp (-s*e.lo) * childWeight v e := by
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left ht (neg_nonpos.mpr hs))) hp) hc

theorem latest (p s t u : ℝ) (hs : 0 ≤ s) (hp : 0 ≤ p) (ht : t ≤ u) :
    p * Real.exp (-s*u) ≤ p * Real.exp (-s*t) :=
  mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left ht (neg_nonpos.mpr hs))) hp

/-- A strict row bound gives a summable bound on expected discounted births. -/
theorem totalBound (W : ℕ → ℝ) (q : ℝ) (hq : q < 1)
    (hn : ∀ n, 0 ≤ W n) (step : ∀ n, W (n+1) ≤ q * W n) (n : ℕ) :
    ∑ j ∈ Finset.range n, W j ≤ W 0 / (1-q) := by
  have key : (1-q)*(∑ j ∈ Finset.range n, W j) + W n ≤ W 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      linarith [step n]
  apply (le_div_iff₀ (by linarith : 0 < 1-q)).mpr
  linarith [hn n]

theorem waitingTransform (a b u : ℝ) (ha : a < 1) (h : u = b+a*u) :
    u = b/(1-a) := by
  rw [eq_div_iff (by linarith : 1-a ≠ 0)]
  linarith

theorem slowSuccess (a b A B : ℝ) (ha : a ≤ A) (hb : b ≤ B)
    (hn : 0 ≤ b) (hu : A < 1) :
    2*(b/(1-a))^2 ≤ 2*(B/(1-A))^2 := by
  have hd : 0 < 1-a := by linarith
  have h : b/(1-a) ≤ B/(1-A) := by
    apply (div_le_div_iff₀ hd (by linarith : 0 < 1-A)).mpr
    exact (mul_le_mul_of_nonneg_left (show 1-A ≤ 1-a by linarith) hn).trans
      (mul_le_mul_of_nonneg_right hb hd.le)
  gcongr

theorem cycleGrowth (a b : ℝ) (ha : a < 1) :
    1 < 2*(b/(1-a))^2 ↔ (1-a)^2 < 2*b^2 := by
  have h : 0 < 1-a := by linarith
  rw [div_pow, ← mul_div_assoc, lt_div_iff₀ (by positivity)]
  simp

/-- Uniform square-integrability of the two-child discounted tree with
    independent daughter subtrees and a common splitting age. -/
theorem secondMoment (M b : ℝ) (hm : 1 < M) (hb : 0 ≤ b) (hs : b ≤ 1/M)
    (V : ℕ → ℝ) (init : V 0 = 1) (step : ∀ n, V (n+1) = b*(V n + 1)) (n : ℕ) :
    V n ≤ 1+1/(M-1) := by
  have d : 0 < M-1 := by linarith
  have t : 0 < M := by linarith
  induction n with
  | zero => rw [init]; linarith [one_div_pos.mpr d]
  | succ n ih =>
    rw [step]
    calc
      _ ≤ b*(1+1/(M-1)+1) := mul_le_mul_of_nonneg_left (by linarith) hb
      _ ≤ 1/M*(1+1/(M-1)+1) := mul_le_mul_of_nonneg_right hs (by positivity)
      _ ≤ 1+1/(M-1) := by
        field_simp
        nlinarith [sq_nonneg (M-1)]

theorem noExtinction (p : ℝ) (hp : p < 1) (h : p = p^2) : p = 0 := by
  have hz : p*(1-p) = 0 := by linarith
  exact (mul_eq_zero.mp hz).resolve_right (by linarith)

theorem splitMoment (M E : ℝ) (hm : 1 < M) (he : 2*E ≤ M) :
    2*E/M^2 ≤ 1/M := by
  have h0 : 0 < M := by linarith
  field_simp
  linarith

theorem seedTail (p : ℝ) (hp : 0 < p) (hu : p ≤ 1) :
    Tendsto (fun n : ℕ => (1-p)^n) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)

theorem frontier (s t v : ℝ) (n : ℕ) (M : ℝ)
    (hs : 0 ≤ s) (ht : t ≤ v) (hm : 1 ≤ M) :
    Real.exp (-s*v)/M^n ≤ Real.exp (-s*t) := by
  exact (div_le_self (Real.exp_pos _).le (one_le_pow₀ hm)).trans
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left ht (neg_nonpos.mpr hs)))

/-- Compare the realised shares after conditioning on finite positive bounds. -/
theorem fractionBound (bad good C c s r t : ℝ)
    (hb : 0 ≤ bad) (hc : 0 < c) (hC : 0 ≤ C)
    (upper : bad ≤ C*Real.exp (s*t)) (lower : c*Real.exp (r*t) ≤ good) :
    bad/(bad+good) ≤ C/c*Real.exp ((s-r)*t) := by
  have hg : 0 < good := lt_of_lt_of_le (by positivity) lower
  have h0 : 0 < c*Real.exp (r*t) := by positivity
  rw [sub_mul, Real.exp_sub, div_mul_div_comm]
  apply (div_le_div_iff₀ (by positivity) h0).mpr
  exact mul_le_mul upper (by linarith) h0.le (by positivity)

theorem dominates (bad good : ℝ → ℝ) (C c s r : ℝ)
    (hc : 0 < c) (hC : 0 ≤ C) (hr : s < r)
    (hb : ∀ᶠ t in atTop, 0 ≤ bad t)
    (upper : ∀ᶠ t in atTop, bad t ≤ C*Real.exp (s*t))
    (lower : ∀ᶠ t in atTop, c*Real.exp (r*t) ≤ good t) :
    Tendsto (fun t => bad t / (bad t + good t)) atTop (𝓝 0) := by
  have lim := (Real.tendsto_exp_atBot.comp
    (tendsto_id.const_mul_atTop_of_neg (sub_neg.mpr hr))).const_mul (C/c)
  rw [mul_zero] at lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim ?_ ?_
  · filter_upwards [hb,lower] with t ht hx
    have : 0 < good t := lt_of_lt_of_le (by positivity) hx
    exact div_nonneg ht (by positivity)
  · filter_upwards [hb,upper,lower] with t ht hu hl
    exact fractionBound _ _ _ _ _ _ _ ht hc hC hu hl

end
end RayRelay
