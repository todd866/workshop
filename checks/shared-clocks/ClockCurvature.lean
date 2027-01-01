import Mathlib

/-! A finite-observation-time curvature identity for a solvable family.
Both integrals are over the open positive half-line. See CLOCK_CURVATURE.md. -/
namespace ClockCurvature
open Real Filter Topology MeasureTheory
noncomputable section

def gap (p : ℝ) := log p + 1/p - 1

theorem gap_pos {p : ℝ} (hp : 0 < p) : 0 ≤ gap p := by
  have h := log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [log_inv] at h
  unfold gap
  rw [one_div]
  linarith

theorem gap_bound {p : ℝ} (hp : 0 < p) : gap p ≤ (p-1)^2/p := by
  calc
    _ ≤ p-1 + 1/p - 1 := by unfold gap; linarith [log_le_sub_one_of_pos hp]
    _ = _ := by field_simp; ring

def power (a b k : ℝ) := (k^2+a^2)/(k^2+b^2)

variable {a b : ℝ}

theorem power_pos (ha : 0 < a) (hb : 0 < b) (k : ℝ) :
    0 < power a b k := by unfold power; positivity

/-- Upper-half-plane contour input on the real axis, in real coordinates.
Here u and v are the real and imaginary parts of the mode logarithmic derivative. -/
theorem flux (p k u v : ℝ) (hp : 0 < p) (hw : v*p=k) :
    k * (2*u*(1-1/p)) = -(2*u*(v-k)) := by
  rw [← hw]
  field_simp
  ring

theorem field_mode (A B z : ℂ) :
    z^2*(z-A)-2*z*(B^2-A^2)+2*A*(B^2-A^2) =
    (z^2+2*(A^2-B^2))*(z-A) := by ring

theorem density_bound (ha : 0 < a) (hb : 0 < b) {k : ℝ} (hk : 0 < k) :
    k^3 * gap (power a b k) ≤ (a^2-b^2)^2 / k := by
  have h₁ : 0 < k^2 + a^2 := by positivity
  have h₂ : 0 < k^2 + b^2 := by positivity
  refine (mul_le_mul_of_nonneg_left (gap_bound (power_pos ha hb k)) (by positivity :
      0 ≤ k^3)).trans ?_
  have hl : k^4 ≤ (k^2+a^2)*(k^2+b^2) := by
    nlinarith [sq_nonneg (a*k), sq_nonneg (a*b), sq_nonneg (b*k)]
  unfold power
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_left hl (sq_nonneg (a^2-b^2))]

def weight (a b k : ℝ) := k^2 * gap (power a b k)

def primitive (a b k : ℝ) :=
  (k^3 * gap (power a b k) + (b^2-a^2)*a^2*k/(k^2+a^2) +
    (a^3-3*a*b^2)*arctan (k/a) + 2*b^3*arctan (k/b))/3

theorem gap_deriv (ha : 0 < a) (hb : 0 < b) (k : ℝ) :
    HasDerivAt (fun x => gap (power a b x))
      (-2*k*(a^2-b^2)^2/((k^2+a^2)^2*(k^2+b^2))) k := by
  have hp := power_pos ha hb k
  have hd := hasDerivAt_id' k
  have hn := (hd.fun_pow 2).add_const (a^2)
  have he := (hd.fun_pow 2).add_const (b^2)
  have h := hn.div he (by dsimp; positivity)
  unfold gap power
  refine ((h.log hp.ne').fun_add ((hasDerivAt_const k 1).div h hp.ne') |>.sub_const 1).congr_deriv ?_
  dsimp
  norm_num
  field_simp
  ring

set_option maxHeartbeats 1500000 in
theorem primitive_deriv (ha : 0 < a) (hb : 0 < b) (k : ℝ) :
    HasDerivAt (primitive a b) (weight a b k) k := by
  have hd := hasDerivAt_id' k
  have h₁ := (hd.fun_pow 3).fun_mul (gap_deriv ha hb k)
  have h₂ := (hd.const_mul ((b^2-a^2)*a^2)).div ((hd.fun_pow 2).add_const (a^2))
    (by dsimp; positivity)
  have h₃ := ((Real.hasDerivAt_arctan (k/a)).comp k (hd.div_const a)).const_mul (a^3-3*a*b^2)
  have h₄ := ((Real.hasDerivAt_arctan (k/b)).comp k (hd.div_const b)).const_mul (2*b^3)
  refine ((((h₁.fun_add h₂).fun_add h₃).fun_add h₄).div_const 3).congr_deriv ?_
  unfold weight
  dsimp
  norm_num
  field_simp
  ring

theorem primitive_limit (ha : 0 < a) (hb : 0 < b) :
    Tendsto (primitive a b) atTop (𝓝 (π/6 * (a^3-3*a*b^2+2*b^3))) := by
  have h₁ : Tendsto (fun k => k^3 * gap (power a b k)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_id.const_div_atTop ((a^2-b^2)^2)) ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with k hk
      exact mul_nonneg (by positivity) (gap_pos (power_pos ha hb k))
    · filter_upwards [eventually_gt_atTop 0] with k hk
      exact density_bound ha hb hk
  have h₂ : Tendsto (fun k : ℝ => k/(k^2+a^2)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_id.const_div_atTop (1:ℝ)) ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with k hk
      positivity
    · filter_upwards [eventually_gt_atTop 0] with k hk
      dsimp
      field_simp
      nlinarith [sq_nonneg a]
  have ht : Tendsto arctan atTop (𝓝 (π/2)) :=
    Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds
  have h₃ := ht.comp (tendsto_id.atTop_div_const ha)
  have h₄ := ht.comp (tendsto_id.atTop_div_const hb)
  have h := (((h₁.add (h₂.const_mul ((b^2-a^2)*a^2))).add
    (h₃.const_mul (a^3-3*a*b^2))).add (h₄.const_mul (2*b^3))).div_const 3
  have eq : (0+(b^2-a^2)*a^2*0+(a^3-3*a*b^2)*(π/2)+2*b^3*(π/2))/3 =
      π/6 * (a^3-3*a*b^2+2*b^3) := by ring
  rw [eq] at h
  unfold primitive
  simpa only [Function.comp_def, id_eq, mul_div_assoc] using h

theorem spectrum_integral (ha : 0 < a) (hb : 0 < b) :
    (∫ k in Set.Ioi 0, weight a b k) = π/6 * (a^3-3*a*b^2+2*b^3) := by
  rw [integral_Ioi_of_hasDerivAt_of_nonneg
    (primitive_deriv ha hb 0).continuousAt.continuousWithinAt
    (fun x _ => primitive_deriv ha hb x)
    (fun x _ => mul_nonneg (sq_nonneg x) (gap_pos (power_pos ha hb x)))
    (primitive_limit ha hb)]
  simp [primitive]

def potential (A : ℝ → ℝ) (b x : ℝ) := 2*((A x)^2-b^2)

def curvature (A : ℝ → ℝ) (b x : ℝ) := 6*potential A b x/(A x)^2

def action (A : ℝ → ℝ) (b x : ℝ) := -4/3 * ((A x)^3-3*A x*b^2)

theorem action_rate {A : ℝ → ℝ} {x : ℝ} (hA : HasDerivAt A (b^2-(A x)^2) x) :
    HasDerivAt (action A b) (potential A b x ^ 2) x := by
  refine (((hA.fun_pow 3).fun_sub ((hA.const_mul 3).mul_const (b^2))).const_mul
    (-4/3)).congr_deriv ?_
  unfold potential
  norm_num
  ring

theorem curvature_integral {A : ℝ → ℝ}
    (hA : ∀ x ≥ 0, HasDerivAt A (b^2-(A x)^2) x)
    (hp : ∀ x ≥ 0, 0 < A x) (hl : Tendsto A atTop (𝓝 b)) :
    (∫ x in Set.Ioi 0, (A x)^4 * (curvature A b x)^2) =
      48 * ((A 0)^3 - 3 * A 0*b^2 + 2*b^3) := by
  have hd (x : ℝ) (hx : 0 ≤ x) :
      HasDerivAt (fun y => 36 * action A b y) (A x ^ 4 * curvature A b x ^ 2) x := by
    refine ((action_rate (hA x hx)).const_mul 36).congr_deriv ?_
    unfold curvature
    have := hp x hx
    field_simp
    ring
  have hlim : Tendsto (fun y => 36 * action A b y) atTop
      (𝓝 (36 * (-4/3 * (b^3-3*b*b^2)))) :=
    (((hl.pow 3).sub ((hl.const_mul 3).mul_const (b^2))).const_mul (-4/3)).const_mul 36
  rw [integral_Ioi_of_hasDerivAt_of_nonneg
    (hd 0 le_rfl).continuousAt.continuousWithinAt (fun x hx => hd x (le_of_lt hx))
    (fun x _ => mul_nonneg (by positivity) (sq_nonneg _)) hlim]
  unfold action
  ring

/-- Reverse Gaussian relative entropy per comoving volume versus integrated
Ricci scalar squared. The mode power is the explicit rational profile. -/
theorem clock_identity {A : ℝ → ℝ} (hb : 0 < b)
    (hA : ∀ x ≥ 0, HasDerivAt A (b^2-(A x)^2) x)
    (hp : ∀ x ≥ 0, 0 < A x) (hl : Tendsto A atTop (𝓝 b)) :
    (∫ k in Set.Ioi 0, weight (A 0) b k) / (4 * π^2) =
    (∫ x in Set.Ioi 0, (A x)^4 * (curvature A b x)^2) / (1152 * π) := by
  rw [spectrum_integral (hp 0 le_rfl) hb, curvature_integral hA hp hl]
  have := Real.pi_pos
  field_simp
  ring

def echo (b c x : ℝ) := c * exp (-2*b*x)
def scale (b c x : ℝ) := b * (1+echo b c x)/(1-echo b c x)

variable {c : ℝ}
theorem echo_bound (hb : 0 < b) (hc : |c| < 1) {x : ℝ} (hx : 0 ≤ x) :
    |echo b c x| < 1 := by
  have he : exp (-2*b*x) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    nlinarith [mul_nonneg hb.le hx]
  rw [echo, abs_mul, abs_of_pos (exp_pos _)]
  exact lt_of_le_of_lt (by simpa using mul_le_mul_of_nonneg_left he (abs_nonneg c)) hc

theorem scale_pos (hb : 0 < b) (hc : |c| < 1) (x : ℝ) (hx : 0 ≤ x) :
    0 < scale b c x := by
  obtain ⟨h₁,h₂⟩ := abs_lt.mp (echo_bound hb hc hx)
  exact div_pos (mul_pos hb (by linarith)) (by linarith)

theorem scale_rate (hb : 0 < b) (hc : |c| < 1) (x : ℝ) (hx : 0 ≤ x) :
    HasDerivAt (scale b c) (b^2-(scale b c x)^2) x := by
  have he : HasDerivAt (echo b c) (c*(exp (-2*b*x)*(-2*b*1))) x :=
    (((hasDerivAt_id' x).const_mul (-2*b)).exp).const_mul c
  have hd : 0 < 1-echo b c x := sub_pos.mpr (abs_lt.mp (echo_bound hb hc hx)).2
  refine (((he.const_add 1).const_mul b).div ((hasDerivAt_const x 1).fun_sub he)
    hd.ne').congr_deriv ?_
  unfold scale
  field_simp
  unfold echo
  ring

theorem scale_limit (hb : 0 < b) (c : ℝ) :
    Tendsto (scale b c) atTop (𝓝 b) := by
  have he : Tendsto (echo b c) atTop (𝓝 0) := by
    have ht : Tendsto (fun x : ℝ => -2*b*x) atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg (by linarith : -2*b < 0)
    unfold echo
    simpa only [Function.comp_def, mul_zero] using (Real.tendsto_exp_atBot.comp ht).const_mul c
  have h := ((he.const_add 1).const_mul b).div
    (tendsto_const_nhds.sub he) (show (1:ℝ)-0 ≠ 0 by norm_num)
  unfold scale
  simpa [Pi.div_def] using h

theorem family_identity (hb : 0 < b) (hc : |c| < 1) :
    (∫ k in Set.Ioi 0, weight (scale b c 0) b k) / (4 * π^2) =
    (∫ x in Set.Ioi 0, (scale b c x)^4 * (curvature (scale b c) b x)^2) /
      (1152 * π) :=
  clock_identity hb (scale_rate hb hc) (scale_pos hb hc) (scale_limit hb c)

def mode (A : ℝ → ℝ) (b : ℝ) (z : ℂ) (x : ℝ) :=
  Complex.exp (z*x) * (z-A x) / (z-b)

def velocity (A : ℝ → ℝ) (b : ℝ) (z : ℂ) (x : ℝ) :=
  Complex.exp (z*x) * (z*(z-A x) - ((b:ℂ)^2-(A x:ℂ)^2)) / (z-b)

theorem oscillator {A : ℝ → ℝ} {x : ℝ} (z : ℂ)
    (h : HasDerivAt A (b^2-(A x)^2) x) :
    HasDerivAt (mode A b z) (velocity A b z x) x ∧
    HasDerivAt (velocity A b z) ((z^2 + potential A b x) * mode A b z x) x := by
  have he := (((hasDerivAt_id' x).ofReal_comp).const_mul z).cexp
  have ha := h.ofReal_comp
  have hc := (hasDerivAt_const x ((b:ℂ)^2)).fun_sub (ha.fun_pow 2)
  constructor
  · refine ((he.fun_mul (ha.const_sub z)).div_const (z-b)).congr_deriv ?_
    unfold velocity
    push_cast
    ring
  · refine ((he.fun_mul (((ha.const_sub z).const_mul z).fun_sub hc)).div_const
      (z-b)).congr_deriv ?_
    unfold mode potential
    push_cast
    ring

theorem initial_power (A : ℝ → ℝ) (b k : ℝ) :
    ‖mode A b (Complex.I*k) 0‖^2 = power (A 0) b k := by
  rw [Complex.sq_norm, mode, Complex.normSq_div]
  simp [Complex.normSq_apply, power]
  ring

theorem vacuum_limit {A : ℝ → ℝ} (hl : Tendsto A atTop (𝓝 b)) (hb : 0 < b) (k : ℝ) :
    Tendsto (fun x => (Complex.I*k - (A x:ℂ))/(Complex.I*k - (b:ℂ))) atTop (𝓝 1) := by
  have hn : Complex.I*k - (b:ℂ) ≠ 0 := by
    intro h
    have u := congrArg Complex.re h
    simp at u
    linarith
  simpa [div_self hn] using
    (hl.ofReal.const_sub (Complex.I*k)).div_const (Complex.I*k - (b:ℂ))

theorem scale_second (hb : 0 < b) (hc : |c| < 1) {x : ℝ} (hx : 0 < x) :
    deriv (deriv (scale b c)) x = potential (scale b c) b x * scale b c x := by
  have he : deriv (scale b c) =ᶠ[𝓝 x] fun u => b^2-(scale b c u)^2 := by
    filter_upwards [lt_mem_nhds hx] with y hy
    exact (scale_rate hb hc y (le_of_lt hy)).deriv
  rw [he.deriv_eq, (((scale_rate hb hc x hx.le).fun_pow 2).const_sub (b^2)).deriv]
  unfold potential
  norm_num
  ring

theorem mode_identity (hb : 0 < b) (hc : |c| < 1) :
    (∫ k in Set.Ioi (0:ℝ), k^2 * gap (‖mode (scale b c) b (Complex.I*k) 0‖^2)) /
      (4 * π^2) =
    (∫ x in Set.Ioi 0, (scale b c x)^4 * (curvature (scale b c) b x)^2) /
      (1152 * π) := by
  simp_rw [initial_power]
  exact family_identity hb hc

end
end ClockCurvature

#print axioms ClockCurvature.gap_pos
#print axioms ClockCurvature.gap_bound
#print axioms ClockCurvature.power_pos
#print axioms ClockCurvature.flux
#print axioms ClockCurvature.field_mode
#print axioms ClockCurvature.density_bound
#print axioms ClockCurvature.gap_deriv
#print axioms ClockCurvature.primitive_deriv
#print axioms ClockCurvature.primitive_limit
#print axioms ClockCurvature.spectrum_integral
#print axioms ClockCurvature.action_rate
#print axioms ClockCurvature.curvature_integral
#print axioms ClockCurvature.clock_identity
#print axioms ClockCurvature.echo_bound
#print axioms ClockCurvature.scale_pos
#print axioms ClockCurvature.scale_rate
#print axioms ClockCurvature.scale_limit
#print axioms ClockCurvature.family_identity
#print axioms ClockCurvature.oscillator
#print axioms ClockCurvature.initial_power
#print axioms ClockCurvature.vacuum_limit
#print axioms ClockCurvature.scale_second
#print axioms ClockCurvature.mode_identity
