import Mathlib

/-! Reversible generation of a four-sign bias. See CLOCK_QUENCH.md for the
Hamiltonian, the analytic estimates and the independent numerical certificate. -/
namespace ClockQuench
noncomputable section
open Finset

/-- X-bits flipped along the first part of the 12-site tour. -/
def prefixMask (j : Fin 12) : ℕ := ![0,1,1,1,1,3,3,7,7,7,7,15] j

def edgeMask (j : Fin 12) : ℕ := ![1,0,0,0,2,0,4,0,0,0,8,0] j

/-- A second lap flips the remaining complement. -/
def tour (j : Fin 24) : ℕ :=
  prefixMask ⟨j.val % 12, Nat.mod_lt _ (by decide)⟩ ^^^ (if j.val < 12 then 0 else 15)

theorem hop_rule : ∀ j : Fin 24, tour (j + 1) =
    tour j ^^^ edgeMask ⟨j.val % 12, Nat.mod_lt _ (by decide)⟩ := by decide

theorem half_rule : ∀ j : Fin 24, tour (j + 12) = tour j ^^^ 15 := by decide

/-- For any mask at a given site, the other reachable mask at that
site has every bit flipped. The eight sectors distinguish all other cases. -/
def label (m : Fin 16) : ℕ := if m.val < 8 then m.val else m.val ^^^ 15

theorem label_eq : ∀ a b : Fin 16, label a = label b ↔
    a = b ∨ (a.val ^^^ b.val) = 15 := by decide

theorem flip_cancel (a b z : ℕ) :
    (a ^^^ z) ^^^ (b ^^^ z) = a ^^^ b := by
  rw [Nat.xor_assoc, ← Nat.xor_assoc z b, Nat.xor_comm z b, Nat.xor_assoc b,
      Nat.xor_self, Nat.xor_zero]

/-- Labels for the X0 X2 X3 preparations. -/
def triple (m : Fin 16) : Bool :=
  (m.val.testBit 0 ^^ m.val.testBit 2) ^^ m.val.testBit 3

def countMasked (pol : Bool) (mask value : ℕ) : ℕ :=
  (univ.filter (fun m : Fin 16 => triple m = pol ∧ (m.val &&& mask) = value)).card

set_option maxHeartbeats 1600000 in
theorem pair_counts : ∀ pol : Bool, ∀ mask : Fin 16,
    mask.val ∈ [3,5,6,9,10,12] → ∀ v : Fin 16, v.val &&& mask.val = v.val →
    countMasked pol mask.val v.val = 2 := by decide

/-- This bound is uniform in the phases and requires no rounding of frequencies. -/
theorem phase_bound {ι : Type} (s : Finset ι) (c p : ι → ℂ) (d : ℂ)
    (h : ∀ i ∈ s, ‖p i‖ ≤ 1) :
    ‖d + ∑ i ∈ s, c i * p i‖ ≤ ‖d‖ + ∑ i ∈ s, ‖c i‖ := by
  refine (norm_add_le _ _).trans (add_le_add le_rfl ((norm_sum_le _ _).trans ?_))
  apply sum_le_sum
  intro i hi
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (h i hi)

/-- Row sums bound the full quadratic form, including off-diagonal
coherences in the initial matter state. -/
theorem row_bound {ι : Type} [Fintype ι] (K : ι → ι → ℂ) (v : ι → ℂ)
    (B : ℝ) (sym : ∀ a b, ‖K a b‖ = ‖K b a‖)
    (hB : ∀ i, ∑ j, ‖K i j‖ ≤ B) (hv : ∑ i, ‖v i‖ ^ 2 = 1) :
    ‖∑ a, ∑ b, star (v a) * K a b * v b‖ ≤ B := by
  have hr : ∑ a, ∑ b, ‖K a b‖ * ‖v a‖ ^ 2 ≤ B := by
    calc
      _ ≤ ∑ a, B * ‖v a‖ ^ 2 := by
        apply sum_le_sum
        intro a _
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right (hB a) (sq_nonneg _)
      _ = B := by rw [← mul_sum, hv, mul_one]
  have hc : ∑ a, ∑ b, ‖K a b‖ * ‖v b‖ ^ 2 ≤ B := by
    rw [sum_comm]
    refine le_trans (le_of_eq ?_) hr
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by rw [sym b a]
  calc
    _ ≤ ∑ a, ∑ b, (‖K a b‖ * ‖v a‖ ^ 2 + ‖K a b‖ * ‖v b‖ ^ 2) / 2 := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun a _ => ?_)
      refine (norm_sum_le _ _).trans (sum_le_sum fun b _ => ?_)
      rw [norm_mul, norm_mul, norm_star]
      nlinarith [mul_nonneg (norm_nonneg (K a b)) (sq_nonneg (‖v a‖ - ‖v b‖))]
    _ ≤ B := by
      simp only [← sum_div, sum_add_distrib]
      linarith

/-- Scalar step in the distance-layer estimate. A is the integral of
the common upper bound on the weak links. -/
theorem integrated_step (A p : ℝ → ℝ) (n : ℕ) (c t : ℝ)
    (hp : Continuous p) (hd : ∀ s, HasDerivAt A (p s) s) (h0 : A 0 = 0) :
    (∫ s in (0 : ℝ)..t, c * p s * A s ^ n / (n.factorial : ℝ)) =
    c * A t ^ (n+1) / ((n+1).factorial : ℝ) := by
  have ha : Continuous A := continuous_iff_continuousAt.mpr fun s => (hd s).continuousAt
  have h : ∀ s, HasDerivAt (fun u => c * A u ^ (n+1) / ((n+1).factorial : ℝ))
      (c * p s * A s ^ n / (n.factorial : ℝ)) s := by
    intro s
    convert (((hd s).pow (n+1)).const_mul c).div_const ((n+1).factorial : ℝ) using 1
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.add_sub_cancel]
    have hn : ((n+1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hf : (n.factorial : ℝ) ≠ 0 := by positivity
    field_simp
  have hi : Continuous (fun s => c * p s * A s ^ n / (n.factorial : ℝ)) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => h s)
    (hi.intervalIntegrable _ _)]
  simp [h0]

/-- The product of complementary layer prefactors is ≤ C.
Use C=1 for a starting component with distinct endpoints and C=2 in general. -/
theorem layer_sum (A C : ℝ) :
    (∑ d ∈ range 7, (C * A ^ d / (d.factorial : ℝ)) *
      (A ^ (6-d) / ((6-d).factorial : ℝ))) = 4 / 45 * C * A ^ 6 := by
  norm_num [sum_range_succ, Nat.factorial]
  ring

theorem six_hops (r A C : ℝ) (u : ℕ → ℝ)
    (hw : |r| ≤ ∑ d ∈ range 7, u d * u (6-d))
    (h : ∀ d < 7, u d * u (6-d) ≤
      (C * A ^ d / (d.factorial : ℝ)) * (A ^ (6-d) / ((6-d).factorial : ℝ))) :
    |r| ≤ 4 / 45 * C * A ^ 6 := by
  rw [← layer_sum]
  exact hw.trans (sum_le_sum fun d hd => h d (mem_range.mp hd))

theorem finite_exposure (r A : ℝ) (h0 : 0 ≤ A) (ha : A ≤ 1/2)
    (h : |r| ≤ 4 / 45 * 1 * A ^ 6) :
    |(1 + r) / 2 - 1 / 2| ≤ 1 / 1440 := by
  have h6 := pow_le_pow_left₀ h0 ha 6
  rw [abs_le] at h ⊢
  constructor <;> linarith

/-- Residual projection estimate in an orthonormal eigenbasis. -/
theorem residual_tail {ι : Type} (s : Finset ι) (c gap : ι → ℝ)
    (d e : ℝ) (hd : 0 < d) (hg : ∀ j ∈ s, d ≤ |gap j|)
    (h : ∑ j ∈ s, (gap j * c j)^2 ≤ e^2) :
    ∑ j ∈ s, c j ^ 2 ≤ (e/d)^2 := by
  rw [div_pow, le_div_iff₀ (by positivity), sum_mul]
  refine le_trans (sum_le_sum ?_) h
  intro j hj
  have hh := pow_le_pow_left₀ hd.le (hg j hj) 2
  rw [sq_abs] at hh
  rw [mul_pow, mul_comm (c j ^ 2)]
  exact mul_le_mul_of_nonneg_right hh (sq_nonneg _)

/-- Scalar conversion from the off-axis norm to eigenvector error.
x is the nonnegative component along the sign-corrected exact vector. -/
theorem vector_error (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hn : |x^2 + y - 1| ≤ 1 / 10^30)
    (ht : y ≤ ((1 / 10^30) / (9 / 10^9))^2) :
    (x - 1)^2 + y < (1 / 10^20)^2 := by
  rw [abs_le] at hn
  have hi : x ≤ 1 + 1/10^28 := by
    by_contra! hh
    nlinarith
  have lo : 1 - 1/10^28 ≤ x := by
    by_contra! hh
    nlinarith
  nlinarith [mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr lo)]

theorem error_budget :
    (24 : ℝ)^3 * (32 / 10^20 + 16 / 10^19) < 1 / 10^12 := by norm_num

theorem average_success (m q T : ℝ) (ht : 10^12 ≤ T)
    (hm : 41/100 < m) (he : |q-m| ≤ 48 / ((9/10^9) * T)) :
    7/10 < (1+q)/2 := by
  have hp : 0 < (9/10^9 : ℝ) * T := by linarith
  have hb : 48 / ((9/10^9 : ℝ) * T) ≤ 1/150 := by
    rw [div_le_iff₀ hp]
    linarith
  rw [abs_le] at he
  linarith

theorem window_success (m q : ℝ) (hm : 795/1000 < m)
    (hw : |q-m| ≤ 8 / 2^20 * 1500) :
    89/100 < (1+q)/2 := by
  rw [abs_le] at hw
  linarith

/-- The comparison uses receiver time in units of the Schwarzschild mass.
The input is the ideal one-way redshift of a radial infaller from rest at infinity. -/
def fallSlope (z : ℝ) : ℝ := -z * (1-z)^4 / 4

def accel : ℝ := 6561/4000

def rocket (s : ℝ) : ℝ := 1 / (10 + accel*s)

theorem matched_start : rocket 0 = 1/10 ∧
    HasDerivAt rocket (fallSlope (1/10)) 0 := by
  constructor
  · norm_num [rocket]
  · unfold rocket
    convert ((hasDerivAt_const (0 : ℝ) (10 : ℝ) |>.add
      ((hasDerivAt_id' (0 : ℝ)).const_mul accel)).inv (by norm_num)) using 1
    · funext x
      simp [one_div]
    · norm_num [fallSlope, accel]

def remaining (z : ℝ) : ℝ := 4/3 * (1/(1-z)^3 - 1)

theorem fall_primitive (p : ℝ → ℝ) (s : ℝ) (h : p s < 1)
    (hd : HasDerivAt p (fallSlope (p s)) s) :
    HasDerivAt (fun x => -remaining (p x)) (p s) s := by
  have hz : 1 - p s ≠ 0 := by linarith
  have hh := (((hd.const_sub 1).pow 3).inv (pow_ne_zero _ hz)).sub_const 1
  unfold remaining
  convert (hh.const_mul (4/3)).neg using 1
  · funext x
    simp [one_div]
  · simp only [Pi.pow_apply]
    unfold fallSlope
    field_simp
    ring

theorem fall_integral (p : ℝ → ℝ) (t : ℝ) (h0 : p 0 = 1/10)
    (hc : Continuous p) (hz : ∀ s ∈ Set.uIcc 0 t, 0 ≤ p s ∧ p s < 1)
    (hd : ∀ s ∈ Set.uIcc 0 t, HasDerivAt p (fallSlope (p s)) s) :
    (∫ s in (0 : ℝ)..t, p s) ≤ 1084/2187 := by
  have h := hz t Set.right_mem_uIcc
  have hh : 0 ≤ remaining (p t) := by
    have hn : 0 < 1 - p t := by linarith [h.2]
    have hb := pow_le_pow_left₀ hn.le (show 1 - p t ≤ 1 by linarith [h.1]) 3
    unfold remaining
    apply mul_nonneg (by norm_num)
    rw [sub_nonneg, le_div_iff₀ (by positivity)]
    simpa using hb
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s hs => fall_primitive p s (hz s hs).2 (hd s hs)) (hc.intervalIntegrable _ _), h0]
  have hv : remaining (1/10) = 1084/2187 := by norm_num [remaining]
  linarith

theorem rocket_integral (t : ℝ) (ht : 0 ≤ t) :
    (∫ s in (0 : ℝ)..t, rocket s) = Real.log (1 + accel*t/10) / accel := by
  have ha : 0 < accel := by norm_num [accel]
  have hf : ∀ s ∈ Set.uIcc 0 t, 0 < 10 + accel*s := by
    rw [Set.uIcc_of_le ht]
    intro s hs
    have : 0 ≤ s := hs.1
    positivity
  have hi : ContinuousOn rocket (Set.uIcc 0 t) := by
    unfold rocket
    have hj : ContinuousOn (fun x : ℝ => 10 + accel*x) (Set.uIcc 0 t) := by fun_prop
    exact ContinuousOn.div (f := fun _ => (1 : ℝ)) continuousOn_const hj (fun s hs => (hf s hs).ne')
  have hd : ∀ s ∈ Set.uIcc 0 t, HasDerivAt
      (fun x => Real.log (1 + accel*x/10) / accel) (rocket s) s := by
    intro s hs
    have hn : 0 < 1 + accel*s/10 := by linarith [hf s hs]
    have hu := ((((hasDerivAt_id' s).const_mul accel).div_const 10).const_add 1).log hn.ne'
    convert hu.div_const accel using 1
    unfold rocket
    have hq := hf s hs
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi.intervalIntegrable]
  simp

theorem rocket_unbounded (B : ℝ) (hb : 0 ≤ B) :
    ∃ t : ℝ, 0 ≤ t ∧ (∫ s in (0 : ℝ)..t, rocket s) = B := by
  have ha : 0 < accel := by norm_num [accel]
  have he : 0 ≤ Real.exp (accel*B) - 1 := by
    rw [sub_nonneg, Real.one_le_exp_iff]
    positivity
  let t := 10 * (Real.exp (accel*B) - 1) / accel
  have ht : 0 ≤ t := by unfold t; positivity
  refine ⟨t, ht, ?_⟩
  rw [rocket_integral t ht, show 1 + accel*t/10 = Real.exp (accel*B) by
    unfold t
    field_simp
    ring, Real.log_exp]
  field_simp

/-- Combine the redshift equation and the six layer estimates at a
multisite starting component. The layer bounds are analytic inputs. -/
theorem infall_bias (p : ℝ → ℝ) (t r : ℝ) (u : ℕ → ℝ) (ht : 0 ≤ t)
    (h0 : p 0 = 1/10) (hc : Continuous p)
    (hz : ∀ s ∈ Set.uIcc 0 t, 0 ≤ p s ∧ p s < 1)
    (hd : ∀ s ∈ Set.uIcc 0 t, HasDerivAt p (fallSlope (p s)) s)
    (hw : |r| ≤ ∑ d ∈ range 7, u d * u (6-d))
    (h : ∀ d < 7, u d * u (6-d) ≤
      (1 * (∫ s in (0 : ℝ)..t, p s) ^ d / (d.factorial : ℝ)) *
      ((∫ s in (0 : ℝ)..t, p s) ^ (6-d) / ((6-d).factorial : ℝ))) :
    |(1+r)/2 - 1/2| ≤ 1/1440 := by
  have hl : 0 ≤ ∫ s in (0 : ℝ)..t, p s := by
    apply intervalIntegral.integral_nonneg ht
    intro s hs
    exact (hz s (by rwa [Set.uIcc_of_le ht])).1
  exact finite_exposure r _ hl ((fall_integral p t h0 hc hz hd).trans (by norm_num))
    (six_hops r _ 1 u hw h)

end
end ClockQuench
#print axioms ClockQuench.hop_rule
#print axioms ClockQuench.half_rule
#print axioms ClockQuench.label_eq
#print axioms ClockQuench.flip_cancel
#print axioms ClockQuench.pair_counts
#print axioms ClockQuench.phase_bound
#print axioms ClockQuench.row_bound
#print axioms ClockQuench.integrated_step
#print axioms ClockQuench.layer_sum
#print axioms ClockQuench.six_hops
#print axioms ClockQuench.finite_exposure
#print axioms ClockQuench.residual_tail
#print axioms ClockQuench.vector_error
#print axioms ClockQuench.error_budget
#print axioms ClockQuench.average_success
#print axioms ClockQuench.window_success
#print axioms ClockQuench.matched_start
#print axioms ClockQuench.fall_primitive
#print axioms ClockQuench.fall_integral
#print axioms ClockQuench.rocket_integral
#print axioms ClockQuench.rocket_unbounded
#print axioms ClockQuench.infall_bias
