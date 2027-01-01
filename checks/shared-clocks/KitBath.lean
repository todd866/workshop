import Mathlib

namespace KitBath

-- The conditional fibre has m states. Retain the uniform catalyst.
theorem undo {m : ℕ} (x r : ZMod m) : r - (r - x) = x := by abel

theorem unique_seed {m : ℕ} (x y : ZMod m) :
    ∃! r : ZMod m, r - x = y := by
  refine ⟨y+x, by abel, ?_⟩
  intro r hr
  rw [← hr]
  abel

theorem local_balance (a b : ℝ) : a*(b/(a+b)) = b*(a/(a+b)) := by
  ring

theorem interior (a : ℝ) :
    a^2/(a^2+1) = 1/2 + ((a^2-1)/(a^2+1))/2 := by
  have h : a^2+1 ≠ 0 := by positivity
  field_simp
  ring

theorem end_le (a : ℝ) (ha : 1 ≤ a) :
    (a-1)/(a+1) ≤ (a^2-1)/(a^2+1) := by
  rw [div_le_div_iff₀ (by linarith) (by positivity)]
  nlinarith

theorem contract (r u v b : ℝ) (hr : 0 ≤ r) (hu : u ≤ b) (hv : v ≤ b) :
    (r/2)*(u+v) ≤ r*b := by
  nlinarith [mul_le_mul_of_nonneg_left hu hr, mul_le_mul_of_nonneg_left hv hr]

theorem covers (r : ℝ) (err : ℕ → ℝ) (hr : 0 ≤ r) (init : err 0 ≤ 1)
    (step : ∀ n, err (n+1) ≤ r*err n) (k : ℕ) : err k ≤ r^k := by
  induction k with
  | zero => simpa using init
  | succ k ih =>
    rw [pow_succ']
    exact (step k).trans (mul_le_mul_of_nonneg_left ih hr)

theorem cost_ratio (a : ℝ) (ha : 1 ≤ a) :
    0 ≤ (a^2-1)/(a^2+1) ∧ (a^2-1)/(a^2+1) < 1 := by
  constructor
  · exact div_nonneg (by nlinarith) (by positivity)
  · rw [div_lt_one (by positivity)]
    linarith

end KitBath
