import Mathlib
namespace ClockSwap

theorem parity_test (x y : ℝ) (h : x^2 + y^2 = 1) :
    0 ≤ (1 + 2*x*y)/2 ∧ (1 + 2*x*y)/2 ≤ 1 := by
  constructor <;> nlinarith [sq_nonneg (x+y), sq_nonneg (x-y)]

theorem swap_imag (x y u v : ℝ) :
    ((x*v-y*u) - (u*y-v*x))/2 = x*v-y*u := by ring

theorem swap_phase (l h : ℝ) :
    Real.cos l * Real.sin h - Real.sin l * Real.cos h = Real.sin (h-l) := by
  rw [Real.sin_sub]
  ring

theorem contrast (a b e f : ℝ) :
    9 * e * ((3*a+b)/24) / f - 9 * e * ((a+3*b)/24) / f =
      (3/4) * e * (a-b) / f := by ring

theorem same_sum (n k : ℝ) :
    (n/2 + 2*k) + (n/2 + 2*(n/2-k)) = 2*n := by ring

theorem maximum (n k : ℝ) (hn : 0 < n) (hk : 0 ≤ k) (hu : k ≤ n/2) :
    |(2*k-n/2)/n| ≤ 1/2 := by
  rw [abs_le]
  constructor
  · rw [le_div_iff₀ hn]; linarith
  · rw [div_le_iff₀ hn]; linarith

theorem positive_window (d : ℝ) (hd : 0 < d) (hu : d ≤ 3/16) :
    0 < Real.sin d := by
  apply Real.sin_pos_of_pos_of_lt_pi hd
  linarith [Real.pi_gt_three]

end ClockSwap
#print axioms ClockSwap.parity_test
#print axioms ClockSwap.swap_imag
#print axioms ClockSwap.swap_phase
#print axioms ClockSwap.contrast
#print axioms ClockSwap.same_sum
#print axioms ClockSwap.maximum
#print axioms ClockSwap.positive_window
