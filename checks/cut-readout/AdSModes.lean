import Mathlib

noncomputable section
namespace AdSModes
open scoped ComplexConjugate
open Filter Topology

def kernel (z w : ℂ) := -Real.log ‖1 - z * conj w‖
def gap (z w : ℂ) := kernel z z + kernel w w - 2 * kernel z w

theorem kernel_sum {z w : ℂ} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) :
    HasSum (fun n : ℕ => ((z^n * conj (w^n)).re / (n : ℝ))) (kernel z w) := by
  have h : ‖z * conj w‖ < 1 := by
    rw [norm_mul, Complex.norm_conj]
    nlinarith [norm_nonneg z, norm_nonneg w]
  have e := (Complex.hasSum_taylorSeries_neg_log h).map Complex.reCLM Complex.reCLM.continuous
  simpa [Function.comp_def, kernel, mul_pow, Complex.log_re, Complex.div_natCast_re] using e

theorem gap_sum {z w : ℂ} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) :
    HasSum (fun n : ℕ => ‖z^n-w^n‖^2 / (n : ℝ)) (gap z w) := by
  have h := ((kernel_sum hz hz).add (kernel_sum hw hw)).sub
    ((kernel_sum hz hw).mul_left 2)
  refine h.congr_fun ?_
  intro n
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

theorem metric_sum {r : ℝ} (hr : |r| < 1) :
    HasSum (fun n : ℕ => ((n:ℝ)+1) * r^(2*n)) (1 / (1-r^2)^2) := by
  have h : ‖r^2‖ < 1 := by rw [norm_pow, Real.norm_eq_abs]; nlinarith [abs_nonneg r]
  simpa [pow_mul] using hasSum_choose_mul_geometric_of_norm_lt_one 1 h

theorem diagonal {z : ℂ} (h : ‖z‖ < 1) : kernel z z = -Real.log (1-‖z‖^2) := by
  have hp : 0 < 1-‖z‖^2 := by nlinarith [norm_nonneg z]
  rw [kernel, Complex.mul_conj, ← Complex.sq_norm, ← Complex.ofReal_one,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp]

theorem disk_identity (z w : ℂ) :
    ‖1-z*conj w‖^2 = (1-‖z‖^2)*(1-‖w‖^2)+‖z-w‖^2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.one_re, Complex.one_im,
    Complex.conj_re, Complex.conj_im]
  ring

theorem hyperbolic {z w : ℂ} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) :
    Real.exp (gap z w) = 1 + ‖z-w‖^2 / ((1-‖z‖^2)*(1-‖w‖^2)) := by
  have a : 0 < 1-‖z‖^2 := by nlinarith [norm_nonneg z]
  have b : 0 < 1-‖w‖^2 := by nlinarith [norm_nonneg w]
  have d : 0 < ‖1-z*conj w‖ := by
    have h : 0 < ‖1-z*conj w‖^2 := by rw [disk_identity]; positivity
    exact lt_of_le_of_ne (norm_nonneg _) (by intro e; rw [← e] at h; norm_num at h)
  rw [gap, diagonal hz, diagonal hw, kernel, mul_neg, sub_neg_eq_add,
      Real.exp_add, Real.exp_add, Real.exp_neg, Real.exp_neg, Real.exp_log a,
      Real.exp_log b, two_mul, Real.exp_add, Real.exp_log d, ← sq, disk_identity]
  field_simp

def read (r : ℝ) (z w : ℂ) := gap (r*z) (r*w) + 2 * Real.log (1-r^2)

theorem radial (r : ℝ) (hr : |r| < 1) (z w : ℂ) (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) :
    read r z w = 2 * Real.log ‖1-(r:ℂ)*z*conj ((r:ℂ)*w)‖ := by
  have u (p : ℂ) (hp : ‖p‖ = 1) : ‖(r:ℂ)*p‖ = |r| := by
    rw [norm_mul, hp, mul_one, Complex.norm_real, Real.norm_eq_abs]
  rw [read, gap, diagonal ((u z hz).trans_lt hr), diagonal ((u w hw).trans_lt hr),
    u z hz, u w hw, sq_abs, kernel]
  ring

theorem boundary {z w : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) (hne : z ≠ w) :
    Tendsto (fun r : ℝ => read r z w) (𝓝[<] 1) (𝓝 (2 * Real.log ‖z-w‖)) := by
  have key : ‖1-z*conj w‖ = ‖z-w‖ := by
    have h := disk_identity z w
    rw [hz, hw] at h
    nlinarith [norm_nonneg (1-z*conj w), norm_nonneg (z-w)]
  have hc : ContinuousAt (fun r : ℝ => ‖1-(r:ℂ)*z*conj ((r:ℂ)*w)‖) 1 := by fun_prop
  have hn : ‖1-((1:ℝ):ℂ)*z*conj (((1:ℝ):ℂ)*w)‖ ≠ 0 := by
    simpa only [Complex.ofReal_one, one_mul, key] using (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne))
  have h := (tendsto_const_nhds (x := (2:ℝ))).mul (hc.tendsto.log hn)
  simp only [Complex.ofReal_one, one_mul, key] at h
  apply (h.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (lt_mem_nhds (show (-1 : ℝ) < 1 by norm_num))] with r hr hl
  exact (radial r (abs_lt.mpr ⟨hl,hr⟩) z w hz hw).symm

def reg (t x : ℝ) := (1-t)^2 + t*x

theorem radial_cost {r : ℝ} (hr : |r| < 1) {z w : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) :
    read r z w = Real.log (reg (r^2) (‖z-w‖^2)) := by
  rw [radial r hr z w hz hw, ← Nat.cast_ofNat (n := 2), ← Real.log_pow,
    disk_identity, ← mul_sub, norm_mul, norm_mul, norm_mul, hz, hw,
    Complex.norm_real, Real.norm_eq_abs, mul_one, sq_abs, mul_pow, sq_abs, reg, sq (1-r^2)]

theorem pairing (t a b c d : ℝ) :
    reg t a * reg t b - reg t c * reg t d =
    t*((1-t)^2*(a+b-c-d)+t*(a*b-c*d)) := by
  unfold reg
  ring

theorem boundary_choice {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    Real.log a + Real.log b < Real.log c + Real.log d ↔ a*b < c*d := by
  rw [← Real.log_mul ha.ne' hb.ne', ← Real.log_mul hc.ne' hd.ne',
    Real.log_lt_log_iff (mul_pos ha hb) (mul_pos hc hd)]

theorem switch (t : ℝ) (ht : 0 < t) (hu : t ≤ 1) :
    reg t 2 * reg t (256/185) < reg t (144/37) * reg t (2/5) ↔ t < 1/3 := by
  have e : reg t 2 * reg t (256/185) - reg t (144/37) * reg t (2/5) =
      (168/185*t*(3-t))*(t-1/3) := by unfold reg; ring
  have h : 0 < 168/185*t*(3-t) := by
    have : 0 < 3-t := by linarith
    positivity
  rw [← sub_neg, e, ← mul_zero (168/185*t*(3-t)), mul_lt_mul_iff_right₀ h, sub_neg]

theorem phase_freedom (u : ℕ → ℂ) (hu : ∀ n, ‖u n‖ = 1) {z w : ℂ}
    (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) :
    HasSum (fun n : ℕ => ‖u n*z^n-u n*w^n‖^2 / (n:ℝ)) (gap z w) := by
  simp only [← mul_sub, norm_mul, hu, one_mul]
  exact gap_sum hz hw

theorem delayed_signal (u v : ℕ → ℂ) (z : ℂ) (j : ℕ) (hj : 0 < j)
    (hz : z ≠ 0) (hne : u j ≠ v j) (h : ∀ n, n ≠ j → u n = v n) :
    0 < ∑' n : ℕ, ‖u n*z^n-v n*z^n‖^2 / (n:ℝ) := by
  rw [tsum_eq_single j (fun n hn => by rw [h n hn, sub_self, norm_zero]; simp)]
  rw [← sub_mul]
  have hp := norm_pos_iff.mpr (mul_ne_zero (sub_ne_zero.mpr hne) (pow_ne_zero j hz))
  positivity

theorem interval_match (c G L eps chord : ℝ) (hg : 0 < G) (he : 0 < eps)
    (hd : 0 < chord) (central : c = 3*L/(2*G)) :
    L * (2*Real.log chord - 2*Real.log eps) / (4*G) =
      c/3 * Real.log (chord/eps) := by
  rw [central, Real.log_div hd.ne' he.ne']
  field_simp
  ring

theorem action_density (n x v : ℝ) :
    v^2 + n^2*x^2 = (v+n*x)^2 - n*(2*x*v) := by ring

theorem mode_cost (n d : ℝ) (hn : 0 < n) : n*(d/n)^2 = d^2/n := by
  field_simp

theorem least_action {n : ℝ} {f v : ℝ → ℝ} (b : ℝ) (hb : 0 ≤ b)
    (hd : ∀ x, HasDerivAt f (v x) x) (hv : Continuous v) :
    n * (f 0 ^ 2 - f b ^ 2) ≤ ∫ x in (0:ℝ)..b, (v x)^2+n^2*(f x)^2 := by
  have hf : Continuous f := continuous_iff_continuousAt.mpr (fun x => (hd x).continuousAt)
  have hp : ∀ x, HasDerivAt (fun t => -n*(f t)^2) (-n*(2*f x*v x)) x := by
    intro x
    simpa using ((hd x).pow 2).const_mul (-n)
  have hft := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0:ℝ)) (b := b) (fun x _ => hp x)
    ((show Continuous (fun x => -n*(2*f x*v x)) by fun_prop).intervalIntegrable _ _)
  have hi := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hb
    ((show Continuous (fun x => -n*(2*f x*v x)) by fun_prop).intervalIntegrable _ _)
    ((show Continuous (fun x => (v x)^2+n^2*(f x)^2) by fun_prop).intervalIntegrable _ _)
    (by intro x _; nlinarith [sq_nonneg (v x + n*f x)])
  rw [hft] at hi
  linarith

theorem attained (n d b : ℝ) (hn : 0 < n) :
    let f := fun x : ℝ => (d/n)*Real.exp (-n*x)
    (∫ x in (0:ℝ)..b, (-n*f x)^2+n^2*(f x)^2) = d^2/n - n*(f b)^2 := by
  intro f
  have hd (x : ℝ) : HasDerivAt f (-n*f x) x := by
    convert (((hasDerivAt_id' x).const_mul (-n)).exp.const_mul (d/n)) using 1
    dsimp [f]
    ring
  have hf : Continuous f := continuous_iff_continuousAt.mpr (fun x => (hd x).continuousAt)
  have hp (x : ℝ) : HasDerivAt (fun t => -n*(f t)^2) ((-n*f x)^2+n^2*(f x)^2) x := by
    convert ((hd x).pow 2).const_mul (-n) using 1
    push_cast
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hp x)
    ((show Continuous (fun x => (-n*f x)^2+n^2*(f x)^2) by fun_prop).intervalIntegrable _ _)]
  rw [show f 0 = d/n by simp [f], ← mode_cost _ _ hn]
  ring

end AdSModes
