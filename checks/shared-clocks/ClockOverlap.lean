import Mathlib

/-! Invert the finite-depth covariance integral. Its physical range is
0 < L < 2R. The formula outside is only a differentiable extension. -/
namespace ClockOverlap
noncomputable section
open MeasureTheory Real

def lens (r L : ℝ) := π * (4/3*r^3 - L*r^2 + L^3/12)

theorem two_caps (r L : ℝ) :
    lens r L = 2 * (π * (r - L/2)^2 * (r - (r-L/2)/3)) := by
  unfold lens
  ring

theorem earlier_cone (r L : ℝ) :
    lens (r+L/2) L = (4*π/3)*r^3 + L/4*(4*π*r^2) := by
  unfold lens
  ring

def moment (w : ℝ → ℝ) (R : ℝ) (j : ℕ) (L : ℝ) :=
  ∫ r in L/2..R, r^j * w r

def cov (w : ℝ → ℝ) (R L : ℝ) :=
  ∫ r in L/2..R, lens r L * w r

variable {w : ℝ → ℝ}

theorem moment_rate (hw : Continuous w) (R : ℝ) (j : ℕ) (L : ℝ) :
    HasDerivAt (moment w R j) (-((L/2)^j*w (L/2))/2) L := by
  have hc : Continuous (fun r : ℝ => r^j*w r) := by fun_prop
  have h := intervalIntegral.integral_hasDerivAt_left
    (hc.intervalIntegrable (L/2) R) (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  have hL : HasDerivAt (fun x : ℝ => x/2) (1/2) L := (hasDerivAt_id' L).div_const 2
  refine (h.comp L hL).congr_deriv ?_
  ring

theorem decompose (hw : Continuous w) (R : ℝ) :
    cov w R = fun L => π * (4/3 * moment w R 3 L -
      L * moment w R 2 L + (1/12 * L^3) * moment w R 0 L) := by
  funext L
  let f := fun (n : ℕ) (r : ℝ) => r^n*w r
  have h (n : ℕ) (a : ℝ) :
      IntervalIntegrable (fun r => a*f n r) volume (L/2) R := by
    apply Continuous.intervalIntegrable
    unfold f
    fun_prop
  unfold cov
  have hel : (fun r => lens r L * w r) =
      fun r => π * (4/3 * f 3 r - L * f 2 r + (1/12*L^3)* f 0 r) := by
    funext r
    unfold lens f
    ring
  rw [hel, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add ((h 3 (4/3)).sub (h 2 L)) (h 0 (1/12*L^3)),
    intervalIntegral.integral_sub (h 3 (4/3)) (h 2 L),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  rfl

theorem cov_first (hw : Continuous w) (R : ℝ) :
    deriv (cov w R) = fun L =>
      π * (1/4 * L^2 * moment w R 0 L - moment w R 2 L) := by
  rw [decompose hw R]
  funext L
  have h := moment_rate hw R
  have k := hasDerivAt_id' L
  have c := fun a : ℝ => hasDerivAt_const L a
  refine HasDerivAt.deriv ?_
  apply HasDerivAt.congr_deriv ((c π).fun_mul
    ((((c (4/3)).fun_mul (h 3 L)).fun_sub (k.fun_mul (h 2 L))).fun_add
      (((c (1/12)).fun_mul (k.fun_pow 3)).fun_mul (h 0 L))))
  norm_num
  ring

theorem cov_second (hw : Continuous w) (R : ℝ) :
    deriv (deriv (cov w R)) = fun L => π/2 * L * moment w R 0 L := by
  rw [cov_first hw R]
  funext L
  have h := moment_rate hw R
  have k := hasDerivAt_id' L
  have c := fun a : ℝ => hasDerivAt_const L a
  refine HasDerivAt.deriv ?_
  apply HasDerivAt.congr_deriv ((c π).fun_mul
    ((((c (1/4)).fun_mul (k.fun_pow 2)).fun_mul (h 0 L)).fun_sub (h 2 L)))
  norm_num
  ring

theorem cov_third (hw : Continuous w) (R : ℝ) :
    deriv (deriv (deriv (cov w R))) =
    fun L => π/2 * moment w R 0 L - π/4 * L * w (L/2) := by
  rw [cov_second hw R]
  funext L
  refine HasDerivAt.deriv ?_
  apply HasDerivAt.congr_deriv (((hasDerivAt_const L (π/2)).fun_mul
    (hasDerivAt_id' L)).fun_mul (moment_rate hw R 0 L))
  norm_num
  ring

def recover (K : ℝ → ℝ) (L : ℝ) :=
  4 * (deriv (deriv K) L - L * deriv (deriv (deriv K)) L) / (π * L^2)

theorem recover_rate (hw : Continuous w) (R L : ℝ) (hL : 0 < L) :
    recover (cov w R) L = w (L/2) := by
  unfold recover
  rw [cov_third hw R, cov_second hw R]
  have hp := Real.pi_pos
  field_simp
  ring

/-- Only an open interval of physical separations is required. -/
theorem local_inverse {K : ℝ → ℝ} (hw : Continuous w) (R L : ℝ) (hL : 0 < L)
    (he : Filter.EventuallyEq (nhds L) K (cov w R)) :
    recover K L = w (L/2) := by
  have hh := he.deriv.deriv
  unfold recover
  rw [hh.eq_of_nhds, hh.deriv.eq_of_nhds]
  exact recover_rate hw R L hL

theorem same_record {v : ℝ → ℝ} (hw : Continuous w) (hv : Continuous v)
    (R T r : ℝ) (hr : 0 < r)
    (he : Filter.EventuallyEq (nhds (2*r)) (cov w R) (cov v T)) :
    w r = v r := by
  have H := (recover_rate hw R (2*r) (by positivity)).symm.trans
    (local_inverse hv T (2*r) (by positivity) he)
  simpa using H

theorem relative_scale (a b k : ℝ) (hk : 0 < k) (hb : 0 < b) :
    (k*a^4)/(k*b^4) = (a/b)^4 := by
  field_simp

theorem tradeoff (a k g : ℝ) (hg : 0 < g) :
    k/g^4 * (g*a)^4 = k*a^4 := by
  field_simp

theorem indistinguishable (a k g : ℝ → ℝ) (hg : ∀ r, 0 < g r) (R : ℝ) :
    cov (fun r => k r / (g r)^4 * (g r*a r)^4) R =
    cov (fun r => k r * (a r)^4) R := by
  have h : (fun r => k r / (g r)^4 * (g r*a r)^4) =
      (fun r => k r * (a r)^4) := by
    funext r
    exact tradeoff _ _ _ (hg r)
  rw [h]

theorem parity_decode (V K : ℝ) :
    (log (exp (-4*(V-K))) - 2 * log (exp (-2*V))) / 4 = K := by
  rw [log_exp, log_exp]
  ring

/-- Two parity readings with a common sign. The shared phase cancels. -/
theorem common_bit (a b z : ℝ) (hz : z^2 = 1) :
    (z*a)*(z*b) = a*b := by
  calc
    _ = z^2*(a*b) := by ring
    _ = _ := by rw [hz, one_mul]

theorem coasting (L t : ℝ) :
    exp (4*(t-L/2)) + L/4 * (4*exp (4*(t-L/2))) =
    exp (4*t) * ((1+L)*exp (-2*L)) := by
  rw [show 4*(t-L/2) = 4*t + (-2*L) by ring, exp_add]
  ring

theorem onset (r t : ℝ) (hr : 0 < r) :
    exp (-(r*t^4)) ≤ 1 := by
  rw [exp_le_one_iff]
  exact neg_nonpos.mpr (by positivity)

theorem volume_factor (p : ℝ) (hp : 0 ≤ p) :
    4*π/3 * (6/((3*p+1)*(2*p+2)*(p+3)*4)) =
    2*π / ((3*p+1)*(2*p+2)*(p+3)) := by
  field_simp
  ring

/-- If B is unchanged under resampling, one of the elapsed discrepancies
must be at least half of the resampled difference. -/
theorem resampling (a b c ε : ℝ) (h : 2*ε < |a-c|) :
    ε < |a-b| ∨ ε < |c-b| := by
  by_contra! ht
  have := abs_sub_le a b c
  rw [abs_sub_comm b c] at this
  linarith [ht.1,ht.2]

/-- k = 1 - cos(theta) is fixed across the separations being compared. -/
def coherence (k V : ℝ) (K : ℝ → ℝ) (L : ℝ) :=
  exp (-2*k*(V-K L))

def invertPhase (k : ℝ) (m : ℝ) (C : ℝ → ℝ) (L : ℝ) :=
  (log (C L) - 2*log m)/(2*k)

theorem phase_identity (k V : ℝ) (hk : 0 < k) (K : ℝ → ℝ) :
    invertPhase k (exp (-k*V)) (coherence k V K) = K := by
  funext L
  unfold invertPhase coherence
  rw [log_exp, log_exp]
  field_simp
  ring

theorem phase_inverse (k V R L : ℝ) (hk : 0 < k) (hL : 0 < L)
    (hw : Continuous w) {C : ℝ → ℝ}
    (he : Filter.EventuallyEq (nhds L) C (coherence k V (cov w R))) :
    recover (invertPhase k (exp (-k*V)) C) L = w (L/2) := by
  refine local_inverse hw R L hL ?_
  have h := phase_identity k V hk (cov w R)
  conv_rhs => rw [← h]
  filter_upwards [he] with x hx
  simp only [invertPhase, hx]

theorem matched_strength (V K : ℝ) (hV : 0 < V) :
    exp (-(1/V)*V) = exp (-1) ∧
      exp (-2*(1/V)*(V-K)) = exp (-2*(1-K/V)) := by
  constructor
  · congr 1
    field_simp
  · congr 1
    field_simp

theorem shifted_history (a b u v : ℝ) :
    (a+u) - (b+v) - (a-b) = u-v := by ring

theorem visibility (V K : ℝ) (hv : 0 < V) (hK : 0 ≤ K) (hle : K ≤ V) :
    exp (-2) ≤ exp (-2*(1-K/V)) ∧ exp (-2*(1-K/V)) ≤ 1 := by
  have hq := (div_le_one hv).mpr hle
  have hq' := div_nonneg hK hv.le
  rw [exp_le_exp, exp_le_one_iff]
  constructor <;> linarith

theorem moment_mono (hw : Continuous w) (hp : ∀ x, 0 ≤ w x)
    (R a b : ℝ) (hab : a ≤ b) :
    moment w R 0 b ≤ moment w R 0 a := by
  simp only [moment, pow_zero, one_mul]
  have he := intervalIntegral.integral_add_adjacent_intervals
    (hw.intervalIntegrable (μ := volume) (a/2) (b/2)) (hw.intervalIntegrable (b/2) R)
  have hn := intervalIntegral.integral_nonneg (μ := volume) (f := w)
    (show a/2 ≤ b/2 by linarith) (fun x _ => hp x)
  linarith

theorem cov_diff (hw : Continuous w) (R : ℝ) :
    Differentiable ℝ (cov w R) ∧ Differentiable ℝ (deriv (cov w R)) := by
  have hm (n : ℕ) : Differentiable ℝ (moment w R n) :=
    fun x => (moment_rate hw R n x).differentiableAt
  constructor
  · rw [decompose hw R]
    fun_prop
  · rw [cov_first hw R]
    fun_prop

def estimate (K : ℝ → ℝ) (L h : ℝ) :=
  2 * (K (L+h) - 2*K L + K (L-h)) / (π*L*h^2)

theorem estimate_side (hw : Continuous w) (R L h s m : ℝ)
    (hh : 0 < h) (hl : h < L)
    (hs : ∀ x ∈ Set.Icc (L-h) (L+h), 0 ≤ s * (moment w R 0 x - m)) :
    0 ≤ s * (estimate (cov w R) L h - m) := by
  let f := fun x => s * (cov w R x - π/12*m*x^3)
  obtain ⟨hK,hd⟩ := cov_diff hw R
  have dc : Differentiable ℝ f := by unfold f; fun_prop
  have h1 : deriv f = fun x => s * (deriv (cov w R) x - π/4*m*x^2) := by
    funext x
    refine HasDerivAt.deriv ?_
    apply HasDerivAt.congr_deriv ((hasDerivAt_const x s).fun_mul
      ((hK x).hasDerivAt.fun_sub ((hasDerivAt_const x (π/12*m)).fun_mul
        ((hasDerivAt_id' x).fun_pow 3))))
    norm_num
    left
    ring
  have dc' : Differentiable ℝ (deriv f) := by rw [h1]; fun_prop
  have h2 (x : ℝ) : deriv (deriv f) x = π/2*x*(s * (moment w R 0 x - m)) := by
    rw [h1]
    refine HasDerivAt.deriv ?_
    apply HasDerivAt.congr_deriv ((hasDerivAt_const x s).fun_mul
      ((hd x).hasDerivAt.fun_sub ((hasDerivAt_const x (π/4*m)).fun_mul
        ((hasDerivAt_id' x).fun_pow 2))))
    rw [cov_second hw R]
    norm_num
    ring
  have hc : ConvexOn ℝ (Set.Icc (L-h) (L+h)) f := by
    apply convexOn_of_deriv2_nonneg' (convex_Icc _ _) dc.differentiableOn dc'.differentiableOn
    intro x hx
    change 0 ≤ deriv (deriv f) x
    rw [h2]
    have hx' : 0 < x := by linarith [hx.1]
    exact mul_nonneg (by positivity) (hs x hx)
  have hi : L-h ≤ L+h := by linarith
  have hm := hc.2 (Set.left_mem_Icc.mpr hi) (Set.right_mem_Icc.mpr hi)
    (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num)
    (by norm_num)
  simp only [smul_eq_mul, show (1:ℝ)/2*(L-h)+1/2*(L+h) = L by ring] at hm
  unfold f at hm
  have hl' : 0 < L := by linarith
  have hp := Real.pi_pos
  unfold estimate
  field_simp
  linarith only [hm]

theorem finite_bracket (hw : Continuous w) (hp : ∀ x, 0 ≤ w x)
    (R L h : ℝ) (hh : 0 < h) (hl : h < L) :
    moment w R 0 (L+h) ≤ estimate (cov w R) L h ∧
    estimate (cov w R) L h ≤ moment w R 0 (L-h) := by
  constructor
  · have ht := estimate_side hw R L h 1 (moment w R 0 (L+h)) hh hl
      (fun x hx => by simpa using sub_nonneg.mpr (moment_mono hw hp R x (L+h) hx.2))
    linarith
  · have ht := estimate_side hw R L h (-1) (moment w R 0 (L-h)) hh hl
      (fun x hx => by linarith [moment_mono hw hp R (L-h) x hx.1])
    linarith

end
end ClockOverlap

#print axioms ClockOverlap.two_caps
#print axioms ClockOverlap.earlier_cone
#print axioms ClockOverlap.moment_rate
#print axioms ClockOverlap.decompose
#print axioms ClockOverlap.cov_first
#print axioms ClockOverlap.cov_second
#print axioms ClockOverlap.cov_third
#print axioms ClockOverlap.recover_rate
#print axioms ClockOverlap.local_inverse
#print axioms ClockOverlap.same_record
#print axioms ClockOverlap.relative_scale
#print axioms ClockOverlap.tradeoff
#print axioms ClockOverlap.indistinguishable
#print axioms ClockOverlap.parity_decode
#print axioms ClockOverlap.common_bit
#print axioms ClockOverlap.coasting
#print axioms ClockOverlap.onset
#print axioms ClockOverlap.volume_factor
#print axioms ClockOverlap.resampling
#print axioms ClockOverlap.phase_identity
#print axioms ClockOverlap.phase_inverse
#print axioms ClockOverlap.matched_strength
#print axioms ClockOverlap.shifted_history
#print axioms ClockOverlap.visibility
#print axioms ClockOverlap.moment_mono
#print axioms ClockOverlap.cov_diff
#print axioms ClockOverlap.estimate_side
#print axioms ClockOverlap.finite_bracket
