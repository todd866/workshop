import Mathlib

/-! Conditional estimates for Gaussian monitoring of one canonical pair.
The detector model and analytic derivations are in CLOCK_MONITOR.md. -/
namespace ClockMonitor
noncomputable section
open Real Finset Filter Topology

def gap (d M : ℝ) := M - (d^2-1)/4

/-- M is effective mass squared in units of H². The substitution
φ = exp (-(d-1)u/2) χ leaves the damping coefficient equal to one. -/
theorem transform (d M x v w : ℝ) :
    let r := (d-1)/2
    (w-2*r*v+r^2*x) + d*(v-r*x) + M*x = w+v+gap d M*x := by
  dsimp [gap]
  ring

theorem conformal (d m : ℝ) (hd : 0 < d) :
    gap d (m+(d-1)/(4*d)*(d*(d+1))) = m := by
  unfold gap
  field_simp
  ring

theorem fixed_sixth (d m : ℝ) :
    gap d (m+(1/6)*(d*(d+1))) = m - (d-3)*(d+1)/12 := by
  unfold gap
  ring

theorem comparison (m : ℝ) :
    0 < gap 3 m ∧ gap 4 m ≤ 0 ↔ 2 < m ∧ m ≤ 15/4 := by
  unfold gap
  norm_num

theorem decreasing {d e : ℝ} (hd : 0 < d) (h : d < e) (m : ℝ) :
    gap e m < gap d m := by
  unfold gap
  nlinarith

def energy (δ x v : ℝ) := (x+v)^2 + δ*x^2

theorem energy_deriv {x v : ℝ → ℝ} {t δ : ℝ}
    (hx : HasDerivAt x (v t) t) (hv : HasDerivAt v (-v t-δ*x t) t) :
    HasDerivAt (fun s => energy δ (x s) (v s)) (-2*δ*(x t)^2) t := by
  convert ((hx.add hv).pow 2).add ((hx.pow 2).const_mul δ) using 1
  · rfl
  · simp only [Pi.add_apply]
    push_cast
    ring

theorem balance {x v : ℝ → ℝ} (δ T : ℝ)
    (hx : ∀ t, HasDerivAt x (v t) t) (hv : ∀ t, HasDerivAt v (-v t-δ*x t) t) :
    2*δ*(∫ t in (0:ℝ)..T, (x t)^2) + energy δ (x T) (v T) = energy δ (x 0) (v 0) := by
  have h : Continuous x := continuous_iff_continuousAt.mpr fun t => (hx t).continuousAt
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0:ℝ)) (b := T)
    (fun t _ => energy_deriv (hx t) (hv t))
    ((by fun_prop : Continuous (fun t => -2*δ*(x t)^2)).intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul] at he
  linarith

theorem tuned_roots (r : ℝ) :
    r^2+r+(-r*(1+r)) = 0 ∧ (-(1+r))^2+(-(1+r))+(-r*(1+r)) = 0 := by
  constructor <;> ring

/-- A shell with volume growth a^(d-1) offsets the squared rescaling.
Here D=d-1. -/
theorem normalize (D t : ℝ) :
    exp (D*t) * exp (-(D/2)*t)^2 = 1 := by
  rw [sq, ← exp_add, ← exp_add, show D*t+ (-(D/2)*t+ -(D/2)*t) = 0 by ring, exp_zero]

def variance (a b c x y : ℝ) := a*x^2+2*b*x*y+c*y^2

/-- One mode with [Q,P]=i. The determinant condition gives a lower
bound in any direction using only the covariance trace. -/
theorem uncertainty {a b c : ℝ}
    (det : 1/4 ≤ a*c-b^2) (x y : ℝ) :
    x^2+y^2 ≤ 4*(a+c)*variance a b c x y := by
  unfold variance
  nlinarith only [mul_le_mul_of_nonneg_right det (by positivity : 0 ≤ x^2+y^2),
    sq_nonneg (a*x+b*y), sq_nonneg (b*x+c*y)]

theorem trace_bound {a b c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (det : 1/4 ≤ a*c-b^2) (x y : ℝ) :
    variance a b c x y ≤ (a+c)*(x^2+y^2) := by
  have hp : 0 < a+c := by
    by_contra! hn
    have he : a = 0 := by linarith
    rw [he] at det
    nlinarith
  apply le_of_mul_le_mul_left _ hp
  unfold variance
  nlinarith only [mul_le_mul_of_nonneg_right det (by positivity : 0 ≤ x^2+y^2),
    sq_nonneg (a*(-y)+b*x), sq_nonneg (b*(-y)+c*x)]

/-- For monitored fraction r, multiplying the covariance update by
its positive denominator verifies the determinant after one pulse. -/
theorem covariance_det (a b c x y r : ℝ) :
    let q := variance a b c x y
    let t := 1+2*r*q
    let A := (a+y^2/2)*t - 2*r*(a*x+b*y)^2
    let B := (b-x*y/2)*t - 2*r*(a*x+b*y)*(b*x+c*y)
    let C := (c+x^2/2)*t - 2*r*(b*x+c*y)^2
    A*C-B^2 = t*(a*c-b^2+q/2) := by
  dsimp [variance]
  ring

/-- z is the probability of silence squared. U is the initial trace
plus half the accumulated squared coupling to all channels. The observed
fraction is at least 1/m, with m a fixed positive integer. -/
structure Run where
  z : ℕ → ℝ
  U : ℕ → ℝ
  q : ℕ → ℝ
  e : ℕ → ℝ
  m : ℕ
  init : z 0 = 1
  uPos : ∀ n, 0 < U n
  zPos : ∀ n, 0 ≤ z n
  qPos : ∀ n, 0 ≤ q n
  mPos : 0 < m
  step : ∀ n, U (n+1) = U n + e n/2
  varianceBound : ∀ n, e n ≤ 4*U n*q n
  probBound : ∀ n, z (n+1)*(1+2*q n/m) ≤ z n

theorem pulse (t : Run) (n : ℕ) :
    t.z (n+1)^t.m * t.U (n+1) ≤ t.z n^t.m * t.U n := by
  have hm : 0 < (t.m:ℝ) := by exact_mod_cast t.mPos
  have hq := t.qPos n
  have hz := t.zPos (n+1)
  have hu := t.uPos n
  have hb : 1+2*t.q n ≤ (1+2*t.q n/t.m)^t.m := by
    have h := one_add_mul_le_pow (show (-2:ℝ) ≤ 2*t.q n/t.m by
      linarith [show 0 ≤ 2*t.q n/t.m by positivity]) t.m
    rwa [mul_div_cancel₀ _ hm.ne'] at h
  calc
    _ ≤ t.z (n+1)^t.m * ((1+2*t.q n/t.m)^t.m * t.U n) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [t.step]
      nlinarith [t.varianceBound n, mul_le_mul_of_nonneg_right hb hu.le]
    _ = (t.z (n+1)*(1+2*t.q n/t.m))^t.m * t.U n := by rw [mul_pow, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (t.probBound n) _) hu.le

theorem cap (t : Run) (n : ℕ) : t.z n^t.m * t.U n ≤ t.U 0 := by
  induction n with
  | zero => simp [t.init]
  | succ n ih => exact (pulse t n).trans ih

theorem diverging (t : Run) (h : Tendsto t.U atTop atTop) :
    Tendsto (fun n => t.z n^t.m) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_const_nhds.div_atTop h (a := t.U 0))
  · exact fun n => pow_nonneg (t.zPos n) _
  · intro n
    exact (le_div_iff₀ (t.uPos n)).mpr (cap t n)

/-- A lower bound for a centred Gaussian when the summed variances
of the monitored quadratures are finite. -/
theorem quiet_lower (z q : ℕ → ℝ) (hz : z 0 = 1)
    (hq : ∀ n, 0 ≤ q n) (step : ∀ n, z (n+1)*(1+2*q n) = z n) (N : ℕ) :
    exp (-2*∑ i ∈ range N, q i) ≤ z N := by
  induction N with
  | zero => simp [hz]
  | succ n ih =>
    rw [sum_range_succ, mul_add, exp_add, neg_mul, neg_mul, exp_neg (2*q n)]
    have hp : 0 < 1+2*q n := by linarith [hq n]
    apply le_of_mul_le_mul_right _ hp
    rw [step, mul_assoc]
    have hh : (exp (2*q n))⁻¹ * (1+2*q n) ≤ 1 := by
      rw [inv_mul_le_iff₀ (exp_pos _), mul_one]
      linarith [add_one_le_exp (2*q n)]
    rw [neg_mul] at ih
    exact (mul_le_of_le_one_right (exp_pos _).le hh).trans ih

/-- In two dimensions, dropping the conjugate kick decreases the
covariance. The rank-one conditioning step with the kick removed
has determinant ratio 1/(1+2rq). -/
theorem classical_det (a b c x y r : ℝ) :
    let t := 1+2*r*variance a b c x y
    let A := a*t - 2*r*(a*x+b*y)^2
    let B := b*t - 2*r*(a*x+b*y)*(b*x+c*y)
    let C := c*t - 2*r*(b*x+c*y)^2
    A*C-B^2 = t*(a*c-b^2) := by
  dsimp [variance]
  ring

theorem gram_step (a b c x y : ℝ) :
    (a+x^2)*(c+y^2)-(b+x*y)^2 =
      (a*c-b^2) + variance c (-b) a x y := by
  unfold variance
  ring

theorem gram_identity {n : ℕ} (x y : Fin n → ℝ) :
    (∑ i, x i^2)*(∑ i, y i^2) - (∑ i, x i*y i)^2 =
      (∑ i, ∑ j, (x i*y j - y i*x j)^2)/2 := by
  have h : (∑ i, ∑ j, (x i*y j-y i*x j)^2) =
      (∑ i, ∑ j, (x i^2*y j^2+y i^2*x j^2-2*(x i*y i)*(x j*y j))) := by
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    ring
  rw [h]
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← sum_mul]
  ring

/-- The thermal-state determinant bound tends to the inverse square
root of four times the Gram determinant. -/
theorem thermal_bound {a c t : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (ht : 1/2 < t) (b : ℝ) (hh : 0 ≤ a*c-b^2) :
    (t^2-1/4)*(4*(a*c-b^2)) ≤
      (1+2*t*a)*(1+2*t*c)-(2*t*b)^2 := by
  have h0 : 0 < t := by linarith
  nlinarith only [hh, mul_nonneg h0.le ha, mul_nonneg h0.le hc]

/-- At the conformal threshold the velocity fundamental solution at
a positive integer layer is at least 1-exp(-1). -/
theorem critical_sample {u : ℝ} (hu : 1 ≤ u) : 0 < 1-exp (-1) ∧
    1-exp (-1) ≤ 1-exp (-u) := by
  constructor
  · exact sub_pos.mpr (exp_lt_one_iff.mpr (by norm_num))
  · exact sub_le_sub_left (exp_le_exp.mpr (neg_le_neg hu)) _

theorem uncertainty_window {D Z G : ℝ} (hd : 0 < D)
    (h : Z^2*D ≤ G) (p : ℝ) (hp : 0 ≤ p) (hcov : G*(4*p) ≤ D) :
    4*p*Z^2 ≤ 1 := by
  apply le_of_mul_le_mul_right _ hd
  nlinarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ 4*p by positivity), hcov]

/-- Gram growth from one initial vector (a,0) and N later velocity components. -/
theorem gram_lower {n : ℕ} (x y : Fin n → ℝ) (a b : ℝ)
    (h : ∀ i, b ≤ (y i)^2) :
    a^2 * (n*b) ≤
      (a^2 + ∑ i, x i^2)*(∑ i, y i^2) - (∑ i, x i*y i)^2 := by
  have hsum : n*b ≤ ∑ i, y i^2 := by
    simpa using (sum_le_sum (s := univ) (fun i _ => h i))
  have hg := gram_identity x y
  have hp : 0 ≤ (∑ i, ∑ j, (x i*y j - y i*x j)^2)/2 := by positivity
  nlinarith only [hg, hp, mul_le_mul_of_nonneg_left hsum (sq_nonneg a)]

/-- Eliminate the nonlinear conditioning denominator. In a pure Gaussian
the increment of the weighted variance along any test vector is a
multiple of the squared determinant of the two directions. -/
theorem area_recurrence {a b c : ℝ} (pure : a*c-b^2 = 1/4)
    (x y u v T : ℝ) :
    let q := variance a b c x y
    let D := 1+2*q
    let C := u*(a*x+b*y)+v*(b*x+c*y)
    let L := x*v-y*u
    T*(D*variance a b c u v - 2*C^2 + D*L^2/2) =
      T*variance a b c u v + (T+T*D)*L^2/2 := by
  have h := congrArg (fun t : ℝ => 2*T*(x*v-y*u)^2*t) pure
  dsimp [variance] at *
  linarith only [h]

/-- A discrete Gronwall estimate. A summable sequence of nonnegative
weights gives a uniform bound, even for arbitrarily long records. -/
theorem feedback_bound (z w : ℕ → ℝ) (B : ℝ) (hb : 0 ≤ B)
    (hw : ∀ i, 0 ≤ w i) (step : ∀ n, z n ≤ B + ∑ i ∈ range n, w i * z i)
    (n : ℕ) : z n ≤ B*exp (∑ i ∈ range n, w i) := by
  refine (step n).trans ?_
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ, exp_add, ← mul_assoc]
    have h := mul_le_mul_of_nonneg_left ((step n).trans ih) (hw n)
    have hh := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (w n))
      (show 0 ≤ B * exp (∑ i ∈ range n, w i) by positivity)
    linarith

/-- At the threshold the sampled field row approaches (1,1).
The earlier index controls the pair determinant. -/
theorem critical_pair {x y : ℝ} (h : x ≤ y) :
    0 ≤ 1*(1-exp (-y))-(1-exp (-x))*1 ∧
      1*(1-exp (-y))-(1-exp (-x))*1 ≤ exp (-x) := by
  have ht : exp (-y) ≤ exp (-x) := exp_le_exp.mpr (neg_le_neg h)
  constructor <;> linarith [exp_pos (-y)]

/-- For two probes on the initial vacuum, the recursion reduces to one
squared oriented area. Reversing the pulses changes only its multiplier. -/
def two (a b L : ℝ) := 1+a+b+(2+a)*L^2

theorem vacuum_pair (x y u v : ℝ) :
    let D := 1+x^2+y^2
    let q := (u^2+v^2)/2
    let c := (x*u+y*v)/2
    let L := x*v-y*u
    D + 2*(D*q-2*c^2+D*L^2/2) = two (x^2+y^2) (u^2+v^2) L := by
  dsimp [two]
  ring

theorem order_effect (a b L : ℝ) :
    two a b L - two b a (-L) = (a-b)*L^2 := by
  unfold two
  ring

theorem distinguish (a b L : ℝ) :
    two a b L ≠ two b a (-L) ↔ a ≠ b ∧ L ≠ 0 := by
  rw [← sub_ne_zero, order_effect, mul_ne_zero_iff, sub_ne_zero]
  simp

end
end ClockMonitor
#print axioms ClockMonitor.transform
#print axioms ClockMonitor.conformal
#print axioms ClockMonitor.fixed_sixth
#print axioms ClockMonitor.comparison
#print axioms ClockMonitor.decreasing
#print axioms ClockMonitor.energy_deriv
#print axioms ClockMonitor.balance
#print axioms ClockMonitor.tuned_roots
#print axioms ClockMonitor.normalize
#print axioms ClockMonitor.uncertainty
#print axioms ClockMonitor.trace_bound
#print axioms ClockMonitor.covariance_det
#print axioms ClockMonitor.pulse
#print axioms ClockMonitor.cap
#print axioms ClockMonitor.diverging
#print axioms ClockMonitor.quiet_lower
#print axioms ClockMonitor.classical_det
#print axioms ClockMonitor.gram_step
#print axioms ClockMonitor.gram_identity
#print axioms ClockMonitor.thermal_bound
#print axioms ClockMonitor.critical_sample
#print axioms ClockMonitor.uncertainty_window
#print axioms ClockMonitor.gram_lower
#print axioms ClockMonitor.area_recurrence
#print axioms ClockMonitor.feedback_bound
#print axioms ClockMonitor.critical_pair
#print axioms ClockMonitor.vacuum_pair
#print axioms ClockMonitor.order_effect
#print axioms ClockMonitor.distinguish
