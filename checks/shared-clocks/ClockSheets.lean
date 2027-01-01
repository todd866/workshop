import Mathlib

/-! Conditional matter records on a volume interval. See CLOCK_SHEETS.md.
Analytic inputs include the choice of inner product, the constraint evolution
and the bounds on its integrated matrix elements. -/

namespace ClockSheets
open Filter Topology
noncomputable section

/-- Each summand may absorb the square root of a mixture weight. -/
theorem separable {ι : Type*} (s : Finset ι) (a b c d : ι → ℂ) :
    ‖∑ j ∈ s, (a j * d j) * star (b j * c j)‖ ^ 2 ≤
    (∑ j ∈ s, ‖a j * c j‖ ^ 2) * ∑ j ∈ s, ‖b j * d j‖ ^ 2 := by
  have h := norm_sum_le s (fun j => (a j * d j) * star (b j * c j))
  have he : (∑ j ∈ s, ‖(a j * d j) * star (b j * c j)‖) =
      ∑ j ∈ s, ‖a j * c j‖ * ‖b j * d j‖ := by
    apply Finset.sum_congr rfl
    intro j _
    simp only [norm_mul, norm_star]
    ring
  rw [he] at h
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans
    (Finset.sum_mul_sq_le_sq_mul_sq s (fun j => ‖a j * c j‖) (fun j => ‖b j * d j‖))

theorem single_coeff (p a b : ℝ) :
    6 * (-p*a/6) = -p*a ∧ 12 * (-p*b/12) = -p*b := by
  constructor <;> ring

theorem double_coeff (p q a b : ℝ) :
    30 * (p*q*a/90) = -(p * (-q*a/6) + q * (-p*a/6)) ∧
    42 * (p*q*b/252) = -(p * (-q*b/12) + q * (-p*b/12)) := by
  constructor <;> ring

theorem point_minor (p q : ℝ) :
    p*q/90 - (-p/6)*(-q/6) = -(p*q)/60 := by ring

def emptyMass (u v : ℝ) := u + v/3
def exchange (u v : ℝ) := u/252 + v/1296
def doubleMass (u v : ℝ) := u/105300 + v/952560
def sharp : ℝ := 240500 / 154449

theorem even_moments (u v : ℝ) :
    exchange u v = u/(6^2*7) + v/(12^2*9) ∧
    doubleMass u v = u/(90^2*13) + v/(252^2*15) := by
  unfold exchange doubleMass
  constructor <;> ring

theorem dual_identity (u v : ℝ) :
    2 * exchange u v =
    (74/24759) * emptyMass u v + (68250/131) * doubleMass u v := by
  unfold exchange emptyMass doubleMass
  ring

theorem sharp_square (u v : ℝ) :
    (exchange u v)^2 - sharp * emptyMass u v * doubleMass u v =
      (((74/24759) * emptyMass u v - (68250/131) * doubleMass u v)/2)^2 := by
  unfold sharp exchange emptyMass doubleMass
  ring

theorem sharp_bound (u v : ℝ) :
    sharp * emptyMass u v * doubleMass u v ≤ (exchange u v)^2 := by
  apply sub_nonneg.mp
  rw [sharp_square]
  exact sq_nonneg _

theorem sharp_equality (u v : ℝ) :
    (exchange u v)^2 = sharp * emptyMass u v * doubleMass u v ↔
      89*v = 388*u := by
  rw [← sub_eq_zero, sharp_square, sq_eq_zero_iff]
  unfold emptyMass doubleMass
  constructor <;> intro h <;> linarith

theorem sharp_margin : 1.557 < sharp ∧ sharp < 1.558 := by norm_num [sharp]

theorem limit_strict {u v : ℝ} (hu : 0 ≤ u) (h : 0 < u+v) :
    1.5 * emptyMass u v * doubleMass u v < (exchange u v)^2 := by
  have a : 0 < emptyMass u v := by unfold emptyMass; linarith
  have b : 0 < doubleMass u v := by unfold doubleMass; linarith
  have r : 1.5 < sharp := by linarith [sharp_margin.1]
  exact lt_of_lt_of_le (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right r a) b)
    (sharp_bound u v)

theorem eventual_detection {ι : Type*} {l : Filter ι} {u v : ℝ}
    (hu : 0 ≤ u) (h : 0 < u+v) {E C J : ι → ℝ}
    (he : Tendsto E l (𝓝 (emptyMass u v))) (hc : Tendsto C l (𝓝 (exchange u v)))
    (hj : Tendsto J l (𝓝 (doubleMass u v))) :
    ∀ᶠ i in l, 1.5 * E i * J i < C i ^ 2 := by
  have hh := (hc.pow 2).sub (((tendsto_const_nhds (x := (1.5:ℝ))).mul he).mul hj)
  filter_upwards [hh.eventually_const_lt (sub_pos.mpr (limit_strict hu h))] with i hi
  exact sub_pos.mp hi

theorem scaled {P C J z : ℝ} (hp : 0 < z)
    (h : 1.5 * P * (J/z^2) < (C/z)^2) : 1.5 * P * J < C^2 := by
  rw [div_pow, ← mul_div_assoc] at h
  exact (div_lt_div_iff_of_pos_right (sq_pos_of_pos hp)).mp h

theorem linear_test {P C J : ℝ} (hp : 0 ≤ P) (hj : 0 ≤ J)
    (h : 0 < 2*C - (6/10^9)*P - 250000000*J) :
    1.5 * P * J < C^2 := by
  have ha : 0 ≤ 6/10^9*P + 250000000*J := by positivity
  have hb : 6/10^9*P + 250000000*J < 2*C := by linarith
  have hs := pow_lt_pow_left₀ hb ha (by decide : (2:ℕ) ≠ 0)
  nlinarith [sq_nonneg ((6/10^9)*P - 250000000*J)]

theorem finite_gram {a b d u v w : ℝ} (ha : 200 ≤ a) (hb : |b| ≤ 1) (hd : 1/4 ≤ d)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : 0 < u+v) (hw : w^2 ≤ u*v) :
    0 < a*u + 2*b*w + d*v := by
  have hm : b^2 ≤ 1 := by nlinarith [sq_abs b, abs_nonneg b]
  have hc : (b*w)^2 ≤ u*v := by nlinarith [mul_le_mul_of_nonneg_right hm (sq_nonneg w)]
  have hp : 0 < 100*u + v/5 := by linarith
  have hl : 0 < 100*u + v/5 + 2*b*w := by
    by_contra! hh
    have hq := pow_le_pow_left₀ hp.le (show 100*u + v/5 ≤ -(2*b*w) by linarith) 2
    nlinarith [sq_pos_of_pos hp, mul_nonneg hu hv, sq_nonneg (100*u-v/5)]
  linarith [mul_le_mul_of_nonneg_right ha hu, mul_le_mul_of_nonneg_right hd hv]

theorem entry_tail : (2:ℝ) * (3/10)^49 / (1-3/10)^2 < 1/10^24 := by norm_num

theorem gram_error {p c j : ℝ} (hp : |p| ≤ 1/10^24) (hc : |c| ≤ 1/10^24)
    (hj : |j| ≤ 1/10^24) :
    |10^12 * (2*c - (6/10^9)*p - 250000000*j)| ≤ 1/1000 := by
  rw [abs_le] at *
  constructor <;> linarith

theorem gram_certificate {a b d u v w : ℝ}
    (ha : 201 ≤ a) (hb : |b| ≤ 0.9) (hd : 0.26 ≤ d)
    {ea eb ed : ℝ} (ha' : |ea| ≤ 0.001) (hb' : |eb| ≤ 0.001) (hd' : |ed| ≤ 0.001)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : 0 < u+v) (hw : w^2 ≤ u*v) :
    0 < (a+ea)*u + 2*(b+eb)*w + (d+ed)*v := by
  rw [abs_le] at hb ha' hb' hd'
  exact finite_gram (by linarith) (by rw [abs_le]; constructor <;> linarith)
    (by linarith) hu hv hs hw

/-- A general symmetric window can dilute the exchange witness. -/
theorem shape_threshold {m n : ℝ} (hn : 0 < n) :
    (1/90:ℝ)^2 * n < (m/36)^2 ↔ 4/25 < m^2/n := by
  rw [lt_div_iff₀ hn]
  constructor <;> intro h <;> linarith

theorem uniform_shape :
    (1/7:ℝ)^2 / (1/13) * (25/4) = (325/196 : ℝ) := by norm_num

theorem two_point_shape {p : ℝ} (hp : 0 < p) :
    (1/90:ℝ)^2 * p < (p/36)^2 ↔ 4/25 < p := by
  rw [shape_threshold hp, sq, mul_div_cancel_right₀ _ hp.ne']

theorem finite_margin {a b d : ℝ}
    (ha : 201 ≤ a) (hb : |b| ≤ 0.9) (hd : 0.26 ≤ d)
    {ea eb ed : ℝ} (ha' : |ea| ≤ 0.001) (hb' : |eb| ≤ 0.001) (hd' : |ed| ≤ 0.001)
    {u v w : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : 0 < u+v) (hw : w^2 ≤ u*v)
    {P C J : ℝ} (hp : 0 ≤ P) (hj : 0 ≤ J)
    (h : 10^12 * (2*C - (6/10^9)*P - 250000000*J) =
      (a+ea)*u + 2*(b+eb)*w + (d+ed)*v) :
    1.5 * P * J < C^2 := by
  apply linear_test hp hj
  have ht := gram_certificate ha hb hd ha' hb' hd' hu hv hs hw
  linarith

theorem majorant {m : ℝ} (hm : 0 ≤ m) :
    (4 + 12:ℝ) * (m+1) ≤ (m+1)*(m+2)*3^2 := by nlinarith

theorem determinant_scales {u v : ℝ} (hu : 0 ≤ u) (hs : 0 < u+v) :
    0 < emptyMass u v ∧ 0 < doubleMass u v ∧ 0 < exchange u v := by
  unfold emptyMass doubleMass exchange
  refine ⟨?_, ?_, ?_⟩ <;> linarith [hu,hs]

end
end ClockSheets

#print axioms ClockSheets.separable
#print axioms ClockSheets.single_coeff
#print axioms ClockSheets.double_coeff
#print axioms ClockSheets.point_minor
#print axioms ClockSheets.even_moments
#print axioms ClockSheets.dual_identity
#print axioms ClockSheets.sharp_square
#print axioms ClockSheets.sharp_bound
#print axioms ClockSheets.sharp_equality
#print axioms ClockSheets.sharp_margin
#print axioms ClockSheets.limit_strict
#print axioms ClockSheets.eventual_detection
#print axioms ClockSheets.scaled
#print axioms ClockSheets.linear_test
#print axioms ClockSheets.finite_gram
#print axioms ClockSheets.entry_tail
#print axioms ClockSheets.gram_error
#print axioms ClockSheets.gram_certificate
#print axioms ClockSheets.shape_threshold
#print axioms ClockSheets.uniform_shape
#print axioms ClockSheets.two_point_shape
#print axioms ClockSheets.finite_margin
#print axioms ClockSheets.majorant
#print axioms ClockSheets.determinant_scales
