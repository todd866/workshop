import Mathlib

/-! Scalar feedback for a terminal spatial harmonic. The continuum load
estimate is a hypothesis here and is derived in SHEAR_TRIM.md. -/
namespace ShearTrim
noncomputable section
open Real

def wave (x : ℝ) := sin (2*π*x)/(2*π)

theorem harmonic (z x : ℝ) :
    sin (z+2*π*x) - sin z =
    sin z*(cos (2*π*x)-1) + cos z*sin (2*π*x) := by
  rw [Real.sin_add]
  ring

theorem periodic (x : ℝ) (n : ℤ) : wave (x+n) = wave x := by
  unfold wave
  rw [show 2*π*(x+n) = 2*π*x + n*(2*π) by ring, Real.sin_add_int_mul_two_pi]

theorem cubic_pos (x : ℝ) (hx : 0 ≤ x) : |x-wave x| ≤ 7*x^3 := by
  have hp : 0 < 2*π := by positivity
  have h : 0 ≤ 2*π*x := by positivity
  have lo := Real.sin_ge_sub_cube h
  have hi := Real.sin_le h
  have p : (2*π)^2 ≤ 42 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
  unfold wave
  rw [abs_of_nonneg (sub_nonneg.mpr ((div_le_iff₀ hp).mpr (by linarith)))]
  rw [sub_le_comm, le_div_iff₀ hp]
  have g := mul_le_mul_of_nonneg_left p (show 0 ≤ 2*π*x^3 by positivity)
  linarith

theorem cubic (x : ℝ) : |x-wave x| ≤ 7*|x|^3 := by
  rcases le_total 0 x with h|h
  · simpa [abs_of_nonneg h] using cubic_pos x h
  · have q := cubic_pos (-x) (by linarith)
    rw [show wave (-x) = -wave x by simp [wave, neg_div], show -x - -wave x = -(x-wave x) by ring,
       abs_neg] at q
    rwa [abs_of_nonpos h]

theorem step (x s e : ℝ) (hs : |s-wave x| ≤ e) :
    |x-s| ≤ max (8*|x|^3) (8*e) := by
  have h : |x-s| ≤ 7*|x|^3+e := by
    have g := abs_sub_le x (wave x) s
    rw [abs_sub_comm (wave x) s] at g
    linarith [cubic x]
  rcases le_total e (|x|^3) with p|p
  · exact le_max_of_le_left (by linarith)
  · exact le_max_of_le_right (by linarith)

theorem interval (u : ℝ) (u0 : 0 ≤ u) (u1 : u ≤ 1/4) : 8*u^3 ≤ u := by
  nlinarith [mul_le_mul_of_nonneg_left (show u^2 ≤ 1/16 by nlinarith) u0]

def cap : ℕ → ℝ
  | 0 => 1/4
  | n+1 => 8*(cap n)^3

theorem cap_range (n : ℕ) : 0 ≤ cap n ∧ cap n ≤ 1/4 := by
  induction n with
  | zero => norm_num [cap]
  | succ n ih =>
    rw [cap]
    exact ⟨mul_nonneg (by norm_num) (pow_nonneg ih.1 _), (interval _ ih.1 ih.2).trans ih.2⟩

theorem iterate (x s : ℕ → ℝ) (e : ℝ) (he : 0 ≤ e) (ht : e ≤ 1/64)
    (start : |x 0| ≤ 1/4) (next : ∀ j, x (j+1) = x j-s j)
    (sensor : ∀ j, |s j-wave (x j)| ≤ e) (n : ℕ) :
    |x n| ≤ max (cap n) (8*e) := by
  induction n with
  | zero => exact le_max_of_le_left start
  | succ n ih =>
    rw [next, cap]
    apply le_trans (step _ _ _ (sensor n))
    apply max_le _ (le_max_right _ _)
    rcases le_max_iff.mp ih with h|h
    · exact le_max_of_le_left (by gcongr)
    · exact le_max_of_le_right (by
        apply le_trans _ (interval (8*e) (by linarith) (by linarith))
        gcongr)

theorem carry (n x : ℝ) (hn : 128 ≤ n) (hx : |x| ≤ 1/4) :
    3*n/4 ≤ n+x ∧ n+x ≤ 5*n/4 := by
  rw [abs_le] at hx
  constructor <;> linarith

theorem reciprocal (n x : ℝ) (hn : 128 ≤ n) (hx : |x| ≤ 1/4) :
    |1/(n+x)-1/n| ≤ 2*|x|/n^2 := by
  have a := (carry n x hn hx).1
  have np : 0 < n := by linarith
  have lp : 0 < n+x := by linarith
  rw [show 1/(n+x)-1/n = -x/((n+x)*n) by field_simp; ring,
      abs_div, abs_neg, abs_of_pos (mul_pos lp np)]
  rw [div_le_div_iff₀ (mul_pos lp np) (by positivity)]
  nlinarith only [mul_nonneg (mul_nonneg (abs_nonneg x) np.le)
    (show 0 ≤ 2*(n+x)-n by linarith)]

theorem controller (L s : ℕ → ℝ) (n : ℤ) (e : ℝ)
    (he : 0 ≤ e) (ht : e ≤ 1/64) (start : |L 0 - n| ≤ 1/4)
    (next : ∀ j, L (j+1) = L j-s j)
    (sensor : ∀ j, |s j-wave (L j)| ≤ e) (k : ℕ) :
    |L k - n| ≤ max (cap k) (8*e) := by
  refine iterate (fun j => L j - n) s e he ht start ?_ ?_ k
  · intro j
    rw [next]
    ring
  · intro j
    rw [sub_eq_add_neg (L j) (n : ℝ), ← Int.cast_neg, periodic]
    exact sensor j

theorem cap_three : cap 3 = 1/32768 := by norm_num [cap]

theorem feedback_sign (x : ℝ) (a : 0 < x) (b : x ≤ 1/4) :
    x < x + wave x := by
  have h := cubic_pos x a.le
  have q : 0 ≤ x*(1/16-x^2) := mul_nonneg a.le (by nlinarith)
  nlinarith [le_abs_self (x-wave x)]

end
end ShearTrim
