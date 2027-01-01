import Mathlib

/-! Shell readout of a free conformal field. The field reductions,
capacity construction and scope are given in CLOCK_SHELL.md. -/
namespace ClockShell
noncomputable section
open Real MeasureTheory Filter Topology

/-- Finite propagation to the auxiliary flat Cauchy plane. -/
theorem localisation {X : Type*} [NormedAddCommGroup X] {x y : X}
    {R T r h : ℝ} (h0 : 0 ≤ R) (ht : T ≤ 1) (hr : r ≤ 1)
    (hm : |‖y‖-1| ≤ T*R) (hd : ‖x-y‖ ≤ (r+1)*R)
    (hh : 3*R ≤ h) : |‖x‖-1| ≤ h := by
  calc
    _ = |(‖x‖-‖y‖)+(‖y‖-1)| := by ring_nf
    _ ≤ |‖x‖-‖y‖|+|‖y‖-1| := abs_add_le _ _
    _ ≤ h := by
      linarith [abs_norm_sub_norm_le x y, mul_le_mul_of_nonneg_right ht h0,
        mul_le_mul_of_nonneg_right hr h0]

/-- Angular integral of the equal-time vacuum kernel away from the diagonal. -/
theorem angular {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (hne : r ≠ s) :
    (∫ t in (-1:ℝ)..1, (r^2+s^2-2*r*s*t)⁻¹) =
      log ((r+s)/|r-s|)/(r*s) := by
  let d := fun t : ℝ => r^2+s^2-2*r*s*t
  have hd (t : ℝ) (ht : t ∈ Set.uIcc (-1:ℝ) 1) : 0 < d t := by
    rw [Set.uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)] at ht
    unfold d
    nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hne),
      mul_nonneg (mul_pos hr hs).le (sub_nonneg.mpr ht.2)]
  let f := fun t : ℝ => -log (d t)/(2*r*s)
  have hf (t : ℝ) (ht : t ∈ Set.uIcc (-1:ℝ) 1) : HasDerivAt f (d t)⁻¹ t := by
    have hdt : HasDerivAt d (0-2*r*s*1) t :=
      (hasDerivAt_const _ _).sub ((hasDerivAt_id' t).const_mul _)
    have hp := hd t ht
    convert ((hdt.log hp.ne').neg.div_const (2*r*s)) using 1
    field_simp
    ring
  have hi : IntervalIntegrable (fun t => (d t)⁻¹) volume (-1:ℝ) 1 :=
    (ContinuousOn.inv₀ (by unfold d; fun_prop) (fun t ht => (hd t ht).ne')).intervalIntegrable
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hf hi]
  have hd1 : d 1 = |r-s|^2 := by unfold d; rw [sq_abs]; ring
  have hd0 : d (-1) = (r+s)^2 := by unfold d; ring
  unfold f
  rw [hd1,hd0,log_pow,log_pow, log_div (by positivity) (abs_ne_zero.mpr (sub_ne_zero.mpr hne))]
  push_cast
  ring

def gap (a b l : ℝ) := (a^2+b^2)/2-l
def normalisation (a b l : ℝ) := π/2 * gap a b l
def variance (a b l : ℝ) := 1/(4*π^2*gap a b l)

theorem gap_pos {a b l : ℝ} (ha : 0 < a) (hab : a < b) (hl : l < a^2) :
    0 < gap a b l := by
  unfold gap
  nlinarith

/-- After s²=a²+(b²−a²)sin² θ the mass integral is elementary. -/
theorem mass (a b l : ℝ) :
    (∫ t in (0:ℝ)..π/2, (a^2-l)+(b^2-a^2)*sin t^2) = normalisation a b l := by
  have hi : IntervalIntegrable (fun t => (b^2-a^2)*sin t^2) volume (0:ℝ) (π/2) :=
    (by fun_prop : Continuous (fun t => (b^2-a^2)*sin t^2)).intervalIntegrable _ _
  rw [intervalIntegral.integral_add intervalIntegrable_const hi,
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    integral_sin_sq, sin_zero, cos_pi_div_two, smul_eq_mul]
  unfold normalisation gap
  ring

theorem resolvent_split {x z l : ℝ} (hx : x ≠ z) :
    (x-l)/(x-z) = 1+(z-l)/(x-z) := by
  field_simp [sub_ne_zero.mpr hx]
  ring

/-- Once the logarithmic potential is πr, the normalised displacement
has constant covariance throughout the annulus. -/
theorem flat_potential {a b l r : ℝ} (hr : 0 < r) (hg : 0 < gap a b l) :
    π*r/(8*π^2*r*normalisation a b l) = variance a b l := by
  unfold normalisation variance
  field_simp
  ring

/-- Mean-square optimality against every other normalised smearing.
N is its variance and W is the variance of its difference from Y. -/
theorem minimises {N W V : ℝ} (hw : 0 ≤ W) (he : W=N+V-2*V) : V ≤ N := by linarith

/-- For a real shift in the normalised Y oscillator, the coherent
overlap equals the classical root affinity. -/
theorem coherent_overlap {V : ℝ} (hv : 0 < V) (A : ℝ) :
    exp (-2*(A/(2*√V))^2) = exp (-(A^2)/(2*V)) := by
  rw [div_pow, mul_pow, sq_sqrt hv.le]
  congr 1
  ring

theorem normal_affinity {V : ℝ} (hv : 0 < V) (A : ℝ) :
    (∫ x : ℝ, exp (-((x-A)^2+(x+A)^2)/(4*V))/√(2*π*V)) =
      exp (-(A^2)/(2*V)) := by
  have hx (x : ℝ) :
      exp (-((x-A)^2+(x+A)^2)/(4*V)) = exp (-(A^2)/(2*V))*exp (-(1/(2*V))*x^2) := by
    rw [← exp_add]
    congr 1
    ring
  simp_rw [hx]
  rw [integral_div, integral_const_mul, integral_gaussian,
    show π/(1/(2*V)) = 2*π*V by field_simp, mul_div_cancel_right₀ _ (by positivity)]

/-- For a shell of half-width 3h and an exterior reference shell,
L=log(1/h). Here both inverse variances have been divided by 8π². -/
theorem inverse_gap {L h wide ext : ℝ} (hL : 6 ≤ L) (hh : 0 < h)
    (hs : h ≤ 1/12) (hp : h*L ≤ 1)
    (hw : wide ≤ (1+3*h)^2/(L-3)) (he : 1/(L+3) ≤ ext) :
    wide-ext ≤ 20/(L-3)^2 := by
  have hpos : 0 < L-3 := by linarith
  have hpos' : 0 < L+3 := by linarith
  have h1 : (1+3*h)^2 ≤ 1+7*h := by nlinarith
  have h2 : (1+7*h)*(L+3) - (L-3) ≤ 20 := by nlinarith
  calc
    _ ≤ (1+7*h)/(L-3) - 1/(L+3) := sub_le_sub (hw.trans
      (div_le_div_of_nonneg_right h1 hpos.le)) he
    _ = ((1+7*h)*(L+3) - (L-3))/((L-3)*(L+3)) := by field_simp
    _ ≤ 20/((L-3)*(L+3)) := div_le_div_of_nonneg_right h2 (by positivity)
    _ ≤ _ := by gcongr; nlinarith

/-- Decompose the coherent amplitude into the exterior readout and
a residual in the orthogonal modes. -/
theorem orthogonal_cost {x y A M : ℝ} (he : x^2+y^2=A^2*M/4) {N : ℝ}
    (hx : x^2=A^2*N/4) : y^2=A^2*(M-N)/4 := by linarith

theorem residual_bound (y : ℝ) : √(1-exp (-4*y^2))/2 ≤ |y| := by
  rw [div_le_iff₀ (by norm_num), Real.sqrt_le_iff]
  exact ⟨by positivity, by nlinarith [Real.add_one_le_exp (-4*y^2), sq_abs y]⟩

/-- A fixed success margin imposes a linear cost in the variance. -/
theorem required_budget {A margin V : ℝ} (hv : 0 < V) (hm : 0 ≤ margin)
    (h : margin ≤ √(1-exp (-(A^2)/V))/2) :
    4*margin^2*V ≤ A^2 := by
  have hn : 0 ≤ 1-exp (-(A^2)/V) := by
    rw [sub_nonneg, Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) hv.le
  have hh := pow_le_pow_left₀ hm h 2
  rw [div_pow, Real.sq_sqrt hn] at hh
  rw [← le_div_iff₀ hv]
  rw [neg_div] at hh
  linarith only [hh, Real.add_one_le_exp (-(A^2/V))]

/-- The logarithmic moment of the distance between uniform points
in the unit interval. -/
theorem log_moment :
    (∫ x in (0:ℝ)..1, 2*(1-x)*log x) = -3/2 := by
  have hlog : IntervalIntegrable log volume (0:ℝ) 1 := intervalIntegral.intervalIntegrable_log'
  have hprod : IntervalIntegrable (fun x : ℝ => x*log x) volume (0:ℝ) 1 :=
    hlog.continuousOn_mul continuousOn_id
  have hd (x : ℝ) (hx : x ∈ Set.Ioo (0:ℝ) 1) :
      HasDerivAt (fun t => (t^2/2)*log t - t^2/4) (x*log x) x := by
    have h := (hasDerivAt_id' x).pow 2
    convert (((h.div_const 2).mul (Real.hasDerivAt_log hx.1.ne')).sub
      (h.div_const 4)) using 1
    simp only [Pi.pow_apply]
    push_cast
    have h0 := hx.1
    field_simp
    ring
  have hc : ContinuousOn (fun t : ℝ => (t^2/2)*log t - t^2/4) (Set.Icc 0 1) := by
    have he (t : ℝ) : (t^2/2)*log t - t^2/4 = t/2*(t*log t)-t^2/4 := by ring
    simp_rw [he]
    exact (((continuous_id.div_const 2).mul Real.continuous_mul_log).sub
      ((continuous_id.pow 2).div_const 4)).continuousOn
  have hval := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (by norm_num : (0:ℝ) ≤ 1) hc hd hprod
  have hid (t : ℝ) : 2*(1-t)*log t = 2*(log t-t*log t) := by ring
  simp_rw [hid]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hlog hprod,
    integral_log, hval]
  norm_num

/-- Resolvent integral after changing variables to the tangent of
a half-angle. A,B are the two positive square roots. -/
theorem arc_finite {A B : ℝ} (ha : 0 < A) (hb : 0 < B) (t : ℝ) :
    (∫ x in (0:ℝ)..t, 2/(A^2+B^2*x^2)) = 2/(A*B)*arctan (t*B/A) := by
  have hd (x : ℝ) : HasDerivAt (fun u => 2/(A*B)*arctan (u*B/A))
      (2/(A^2+B^2*x^2)) x := by
    convert (((((hasDerivAt_id' x).mul_const B).div_const A).arctan).const_mul
      (2/(A*B))) using 1
    have h0 : 0 < A^2+B^2*x^2 := by positivity
    field_simp
  have hc : Continuous (fun x : ℝ => 2/(A^2+B^2*x^2)) := by
    exact (continuous_const (y := (2:ℝ))).div
      (by fun_prop : Continuous (fun x : ℝ => A^2+B^2*x^2))
      (fun x => by dsimp; positivity)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    (hc.intervalIntegrable _ _)]
  simp

theorem arc_limit {A B : ℝ} (ha : 0 < A) (hb : 0 < B) :
    Tendsto (fun t => ∫ x in (0:ℝ)..t, 2/(A^2+B^2*x^2)) atTop (𝓝 (π/(A*B))) := by
  simp_rw [arc_finite ha hb]
  rw [show π/(A*B) = 2/(A*B)*(π/2) by ring]
  apply Tendsto.const_mul
  apply (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
  exact (tendsto_id.atTop_mul_const hb).atTop_div_const ha

/-- Inverse variance loss controls the residual advantage even when
the coherent amplitude itself grows with the target scale. -/
theorem exterior_reduction {A V W L y : ℝ}
    (ha : 0 ≤ A) (hL : 3 < L)
    (hgap : V-W ≤ 8*π^2*20/(L-3)^2)
    (he : y^2=A^2*(V-W)/4) :
    √(1-exp (-4*y^2))/2 ≤ √40*π*A/(L-3) := by
  have hl : 0 < L-3 := by linarith
  apply (residual_bound y).trans
  rw [← sq_le_sq₀ (by positivity) (by positivity), sq_abs, div_pow,
    mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 40), he]
  have hh := mul_le_mul_of_nonneg_left hgap (sq_nonneg A)
  field_simp at hh ⊢
  linarith only [hh]

theorem vanishing_residual (k : ℝ) :
    Tendsto (fun L : ℝ => k/√L) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop

/-- If the test is optimised for the same variance, its global coherent
overlap and its own classical affinity force equality. -/
theorem exact_affinity {A V lo best hi : ℝ} (hv : 0 < V)
    (hlo : lo = exp (-2*(A/(2*√V))^2))
    (hhi : hi = ∫ x : ℝ, exp (-((x-A)^2+(x+A)^2)/(4*V))/√(2*π*V))
    (h1 : lo ≤ best) (h2 : best ≤ hi) :
    best = exp (-(A^2)/(2*V)) := by
  rw [hlo, coherent_overlap hv] at h1
  rw [hhi, normal_affinity hv] at h2
  exact le_antisymm h2 h1

/-- The elliptic representation has a controlled remainder even when
the complementary modulus d is exponentially small. -/
theorem elliptic_difference {d t : ℝ} (ht : 0 ≤ t) :
    0 ≤ (1+(d*exp t/2)^2)-(1+(d*sinh t)^2) ∧
      (1+(d*exp t/2)^2)-(1+(d*sinh t)^2) ≤ d^2/2 := by
  rw [Real.sinh_eq]
  have he : exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have h : exp t*exp (-t) = 1 := by rw [← exp_add]; simp
  have hu : 0 ≤ d^2*(exp (-t))^2 := by positivity
  have hb : (exp (-t))^2 ≤ 1 := by nlinarith [exp_pos (-t)]
  constructor <;> nlinarith only [hu, sq_nonneg d, congrArg (fun z => d^2*z) h,
    mul_le_mul_of_nonneg_left hb (sq_nonneg d)]

theorem elliptic_E {c u d : ℝ} (hc : 0 < c) (hu : 1 ≤ u)
    (he : u^2 = 1+d^2*(c^2-1)) :
    0 ≤ (u-1)/c^2 ∧ (u-1)/c^2 ≤ d^2/u := by
  have hp : 0 < u := by linarith
  constructor
  · exact div_nonneg (by linarith) (by positivity)
  · rw [div_le_div_iff₀ (by positivity) hp]
    nlinarith [sq_nonneg d]

/-- The same leading rule holds for the fixed-signal and growing-signal
regimes whenever both bounds have the same limit and the remainder vanishes. -/
theorem optimal_limit {lo hi rem best : ℝ → ℝ} {p : ℝ}
    (hlo : Tendsto lo atTop (𝓝 p)) (hhi : Tendsto hi atTop (𝓝 p))
    (hr : Tendsto rem atTop (𝓝 0)) (hl : ∀ᶠ s in atTop, lo s ≤ best s)
    (hu : ∀ᶠ s in atTop, best s ≤ hi s + rem s) :
    Tendsto best atTop (𝓝 p) := by
  have hs : Tendsto (fun s => hi s + rem s) atTop (𝓝 p) := by simpa using hhi.add hr
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hs hl hu

/-- An upper mass bound slaved to the area of a chord cap gives a
logarithmic integral plus a uniform remainder. -/
theorem cap_error {r h : ℝ} (hr : 0 < r) (hh : 0 ≤ h) (hs : h ≤ r/2) :
    1/(r-h)^2 ≤ 1/r^2 + 8*h/r^3 := by
  have hp : 0 < r-h := by linarith
  field_simp
  nlinarith only [mul_nonneg hh (sq_nonneg (r-2*h)), mul_nonneg hh (mul_nonneg hr.le
    (show 0 ≤ r-2*h by linarith)), mul_nonneg hr.le (sq_nonneg h), pow_nonneg hh 3]

theorem area_remainder {h : ℝ} (hh : 0 < h) (hs : h ≤ 1) :
    (∫ r in 2*h..2, (1/r^2+8*h/r^3)*(r/2)) =
      log (1/h)/2+2-2*h := by
  let f := fun r => log r/2 - 4*h/r
  have hp (r : ℝ) (hr : r ∈ Set.uIcc (2*h) 2) : 0 < r := by
    rw [Set.uIcc_of_le (by linarith : 2*h ≤ 2)] at hr
    linarith [hr.1]
  have hd (r : ℝ) (hr : r ∈ Set.uIcc (2*h) 2) :
      HasDerivAt f ((1/r^2+8*h/r^3)*(r/2)) r := by
    have h0 := hp r hr
    convert (((Real.hasDerivAt_log h0.ne').div_const 2).sub
      ((hasDerivAt_const r (4*h)).div (hasDerivAt_id' r) h0.ne')) using 1
    field_simp
    ring
  have hc : ContinuousOn (fun r : ℝ => (1/r^2+8*h/r^3)*(r/2)) (Set.uIcc (2*h) 2) := by
    have hn (r : ℝ) (hr : r ∈ Set.uIcc (2*h) 2) : r ≠ 0 := (hp r hr).ne'
    fun_prop (disch := intros; apply pow_ne_zero; apply hn; assumption)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
  unfold f
  rw [Real.log_mul (by norm_num) hh.ne', Real.log_div (by norm_num) hh.ne', Real.log_one]
  field_simp
  ring

theorem sensor_noise {n : ℕ} (w : Fin n → ℝ) {d : ℝ}
    (hn : ∀ i, 0 ≤ w i) (hm : ∀ i, w i ≤ d^2/4) (hs : ∑ i, w i = 1) :
    ∑ i, w i^2 ≤ d^2/4 := by
  calc
    _ ≤ ∑ i, d^2/4*w i := Finset.sum_le_sum fun i _ => by
      rw [sq]; exact mul_le_mul_of_nonneg_right (hm i) (hn i)
    _ = _ := by rw [← Finset.mul_sum, hs, mul_one]

/-- For each event the effect is conjugated by the joint parity.
A parity-blind test has identical expectation on the two signs. -/
theorem blind_effect {M : Type*} [Monoid M] (P E : M)
    (hP : P*P = 1) (hE : Commute P E) (state : M → ℝ) :
    state (P*E*P) = state E := by rw [hE.eq, mul_assoc, hP, mul_one]

theorem sequence_symmetry {M : Type*} [Monoid M] (P : M) (gates : List M)
    (hc : ∀ g ∈ gates, Commute P g) : Commute P gates.prod := by
  induction gates with
  | nil => exact Commute.one_right P
  | cons a l ih =>
    rw [List.prod_cons]
    exact (hc a (by simp)).mul_right (ih (fun x hx => hc x (by simp [hx])))

end
end ClockShell
#print axioms ClockShell.localisation
#print axioms ClockShell.angular
#print axioms ClockShell.gap_pos
#print axioms ClockShell.mass
#print axioms ClockShell.resolvent_split
#print axioms ClockShell.flat_potential
#print axioms ClockShell.minimises
#print axioms ClockShell.coherent_overlap
#print axioms ClockShell.normal_affinity
#print axioms ClockShell.inverse_gap
#print axioms ClockShell.orthogonal_cost
#print axioms ClockShell.residual_bound
#print axioms ClockShell.required_budget
#print axioms ClockShell.log_moment
#print axioms ClockShell.arc_finite
#print axioms ClockShell.arc_limit
#print axioms ClockShell.exterior_reduction
#print axioms ClockShell.vanishing_residual
#print axioms ClockShell.exact_affinity
#print axioms ClockShell.elliptic_difference
#print axioms ClockShell.elliptic_E
#print axioms ClockShell.optimal_limit
#print axioms ClockShell.cap_error
#print axioms ClockShell.area_remainder
#print axioms ClockShell.sensor_noise
#print axioms ClockShell.blind_effect
#print axioms ClockShell.sequence_symmetry
