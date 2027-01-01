import Mathlib

/-! Fixed spheres on the free scalar plateau. The input dynamics and
half-line Fourier sign law are analytical inputs, see CLOCK_ODDS.md. -/
namespace ClockOdds
noncomputable section
open Real Set Finset

/-- B = remaining comoving radius times aH at entry. E = exp (2αX). -/
def inside (B s E : ℝ) : Prop := E < 1 + 2 * (1-s) * B

theorem crossing {B s E : ℝ} (h : 0 < E) :
    s * B / E = 1 ↔ E = s * B := by
  rw [div_eq_iff h.ne', one_mul, eq_comm]

theorem protected_iff (B s : ℝ) :
    inside B s (s*B) ↔ (3*s-2)*B < 1 := by
  unfold inside
  constructor <;> intro h <;> linarith

theorem uniform {s : ℝ} (hs : s ≤ 1) :
    (∀ B : ℝ, 0 < B → 1 < s*B → inside B s (s*B)) ↔ s ≤ 2/3 := by
  constructor
  · intro h
    by_contra! hn
    have hp : 0 < 3*s-2 := by linarith
    have hB : 0 < 2/(3*s-2) := by positivity
    have hx : 1 < s*(2/(3*s-2)) := by
      rw [← mul_div_assoc, lt_div_iff₀ hp]
      linarith
    have hc := (protected_iff _ _).mp (h _ hB hx)
    rw [← mul_div_assoc, div_lt_iff₀ hp] at hc
    linarith
  · intro h B hb _
    exact (protected_iff _ _).mpr (lt_of_le_of_lt
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) hb.le) zero_lt_one)

theorem invariant {A Z E : ℝ} (h : 0 < E) :
    (A * E) * (Z / E) = A * Z := by
  field_simp

/-- Compare fixed-ball expansion Z at entry with the threshold for
protecting the centre at E. Surface protection uses 'inside' instead. -/
theorem centre {s : ℝ} (hs : 0 < s) (B E : ℝ) :
    inside B 0 E ↔ s*(E-1)/2 < s*B := by
  unfold inside
  rw [mul_div_assoc, mul_lt_mul_iff_right₀ hs]
  constructor <;> intro h <;> linarith

theorem canonical {κ W r a : ℝ} (hκ : 0 < κ) (hW : 0 < W)
    (hr : 0 < r) (ha : 0 < a) (H : ℝ) :
    let A := 4*π*a^2*r^2
    let p := -6*W*a^2*H/κ
    let f := (4*π*r^3/3)/W
    (-(κ*f)*(a*p/(2*A))) = r*a*H := by
  dsimp
  field_simp
  ring

theorem charge {W : ℝ} (hW : 0 < W) (r a α v : ℝ) :
    let A := 4*π*a^2*r^2
    let f := (4*π*r^3/3)/W
    A*(r*a*(α*v)) = 3*α*f*(W*a^3*v) := by
  dsimp
  field_simp

theorem scalar_scale {α f h : ℝ} (ha : 0 < α) (hf : 0 < f)
    (hh : 0 < h) (p : ℝ) :
    3*α*f*p / ((6*α^2)*f*h) = p / (2*α*h) := by
  field_simp
  ring

theorem area_scale {G f h : ℝ} (hG : 0 < G) (hf : 0 < f)
    (hh : 0 < h) (A : ℝ) :
    2*π*(A/((8*π*G)*f*h)) = A/(4*G*h*f) := by
  field_simp
  ring

def err (x : ℝ) := 1 / (1 + exp x)

theorem log_odds (x : ℝ) : log ((1 - err x) / err x) = x := by
  have h : (1 - err x) / err x = exp x := by
    unfold err
    have hd : 0 < 1 + exp x := by positivity
    field_simp
    ring
  rw [h, log_exp]

theorem shift_gap {r t : ℝ} (hr : 0 < r) (ht : 0 < t) :
    1/(1+r*t) + t/(t+r) - 2/(1+r) =
    r*(r-1)*(t-1)^2 / ((1+r)*(1+r*t)*(t+r)) := by
  field_simp
  ring

theorem symmetric_noise {x : ℝ} (hx : 0 ≤ x) (y : ℝ) :
    err x ≤ (err (x+y) + err (x-y))/2 := by
  have h := shift_gap (exp_pos x) (exp_pos y)
  have hy : 1/(1+exp x/exp y) = exp y/(exp y+exp x) := by
    field_simp
  have hp : 0 ≤ exp x-1 := sub_nonneg.mpr (one_le_exp_iff.mpr hx)
  have hz : 0 ≤ 1/(1+exp x*exp y) + exp y/(exp y+exp x) - 2/(1+exp x) :=
    h.symm ▸ (by positivity : 0 ≤ exp x*(exp x-1)*(exp y-1)^2 /
      ((1+exp x)*(1+exp x*exp y)*(exp y+exp x)))
  unfold err
  rw [exp_add, exp_sub, hy]
  linarith [show 2/(1+exp x) = 2*(1/(1+exp x)) by ring]

def slope (x : ℝ) := -exp x/(1+exp x)^2

theorem derivative (x : ℝ) : HasDerivAt err (slope x) x := by
  have hd : 1+exp x ≠ 0 := by positivity
  simpa [err, slope] using!
    (hasDerivAt_const x (1 : ℝ)).div ((Real.hasDerivAt_exp x).const_add 1) hd

theorem increasing {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    slope x ≤ slope y := by
  have h : 1 ≤ exp x := one_le_exp_iff.mpr hx
  have h' := exp_le_exp.mpr hxy
  have hh := one_le_mul_of_one_le_of_one_le h (h.trans h')
  unfold slope
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [mul_nonneg (sub_nonneg.mpr h') (sub_nonneg.mpr hh)]

theorem between {x y : ℝ} (h : x < y) :
    ∃ z ∈ Ioo x y, err y - err x = slope z * (y-x) := by
  obtain ⟨z,hz,he⟩ := exists_deriv_eq_slope err h
    (fun t _ => (derivative t).continuousAt.continuousWithinAt)
    (fun t _ => (derivative t).differentiableAt.differentiableWithinAt)
  rw [(derivative z).deriv] at he
  exact ⟨z,hz,((eq_div_iff (sub_pos.mpr h).ne').mp he).symm⟩

theorem tangent {x m : ℝ} (hx : 0 ≤ x) (hm : 0 ≤ m) :
    err m + slope m * (x-m) ≤ err x := by
  rcases lt_trichotomy x m with h|h|h
  · obtain ⟨z,hz,he⟩ := between h
    have hz0 : 0 ≤ z := hx.trans hz.1.le
    linarith [mul_le_mul_of_nonneg_right (increasing hz0 hz.2.le) (sub_nonneg.mpr h.le)]
  · simp [h]
  · obtain ⟨z,hz,he⟩ := between h
    linarith [mul_le_mul_of_nonneg_right (increasing hm hz.1.le) (sub_nonneg.mpr h.le)]

theorem packet {n : ℕ} (w x : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hx : ∀ i, 0 ≤ x i) (total : ∑ i, w i = 1) :
    err (∑ i, w i * x i) ≤ ∑ i, w i * err (x i) := by
  let m := ∑ i, w i * x i
  have hm : 0 ≤ m := sum_nonneg fun i _ => mul_nonneg (hw i) (hx i)
  calc
    err m = ∑ i, (w i * (err m - slope m * m) + slope m * (w i * x i)) := by
      rw [sum_add_distrib, ← sum_mul, ← mul_sum, total]
      change err m = 1 * _ + slope m * m
      ring
    _ ≤ _ := sum_le_sum fun i _ => by
      linarith [mul_le_mul_of_nonneg_left (tangent (hx i) hm) (hw i)]

theorem area_required {x ε : ℝ} (hε : 0 < ε) (hlt : ε < 1) (h : err x ≤ ε) :
    log ((1-ε)/ε) ≤ x := by
  rw [Real.log_le_iff_le_exp (div_pos (sub_pos.mpr hlt) hε)]
  unfold err at h
  rw [div_le_iff₀ (by positivity)] at h
  rw [div_le_iff₀ hε]
  linarith

/-- Multiplying all outcomes by a positive scale preserves the sign but
changes a nonzero cutoff. -/
theorem scaled_threshold {E : ℝ} (he : 0 < E) (z b : ℝ) :
    b < z/E ↔ b*E < z := lt_div_iff₀ he

theorem finite_budget {n : ℕ} (w x : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hx : ∀ i, 0 ≤ x i) (total : ∑ i, w i = 1) {ε : ℝ} (hε : 0 < ε) (hlt : ε < 1)
    (h : ∑ i, w i * err (x i) ≤ ε) :
    log ((1-ε)/ε) ≤ ∑ i, w i * x i :=
  area_required hε hlt ((packet w x hw hx total).trans h)

/-- For a comoving volume readout, γ = 3/2. -/
theorem coordinate_control {x γ : ℝ} (hx : 0 < x) (hg : 1 < γ) :
    err x < err (x/γ) := by
  have hh : x/γ < x := by
    rw [div_lt_iff₀ (by linarith : 0 < γ)]
    nlinarith
  unfold err
  exact one_div_lt_one_div_of_lt (by positivity) (by linarith [exp_lt_exp.mpr hh])

end
end ClockOdds
#print axioms ClockOdds.crossing
#print axioms ClockOdds.protected_iff
#print axioms ClockOdds.uniform
#print axioms ClockOdds.invariant
#print axioms ClockOdds.centre
#print axioms ClockOdds.canonical
#print axioms ClockOdds.charge
#print axioms ClockOdds.scalar_scale
#print axioms ClockOdds.area_scale
#print axioms ClockOdds.log_odds
#print axioms ClockOdds.shift_gap
#print axioms ClockOdds.symmetric_noise
#print axioms ClockOdds.derivative
#print axioms ClockOdds.increasing
#print axioms ClockOdds.between
#print axioms ClockOdds.tangent
#print axioms ClockOdds.packet
#print axioms ClockOdds.area_required
#print axioms ClockOdds.scaled_threshold
#print axioms ClockOdds.finite_budget
#print axioms ClockOdds.coordinate_control
