import Mathlib

namespace ClockWitness

-- Unnormalised coefficient matrix [[i,1],[1,i]] has orthogonal rows.
theorem rows (a b : ℂ) :
    Complex.normSq (Complex.I*a+b) + Complex.normSq (a+Complex.I*b) =
      2*(Complex.normSq a + Complex.normSq b) := by
  simp [Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
  ring

-- Complex Cauchy bound for the final contraction.
theorem contraction (a b c d : ℂ) :
    Complex.normSq (a*c+b*d) ≤
      (Complex.normSq a + Complex.normSq b)*(Complex.normSq c + Complex.normSq d) := by
  have h := Complex.normSq_nonneg (a * star d - b * star c)
  simp [Complex.normSq_apply, Complex.mul_re, Complex.mul_im] at *
  nlinarith

theorem product (a b c d : ℂ)
    (h : Complex.normSq a + Complex.normSq b = 1)
    (k : Complex.normSq c + Complex.normSq d = 1) :
    Complex.normSq ((Complex.I*a+b)*c+(a+Complex.I*b)*d)/4 ≤ 1/2 := by
  have e := contraction (Complex.I*a+b) (a+Complex.I*b) c d
  rw [rows, h, k] at e
  linarith

-- Four real branch expectations. The imaginary part of each even-odd
-- overlap has derivative odd minus even.
theorem slope (a b c d g : ℝ) (mixed : a-b-c+d = -g) :
    ((b-a)+(c-a)+(b-d)+(c-d))/8 = g/4 := by linarith

theorem window (f g t R : ℝ) (ht : 0 < t) (hw : t*R^2 < 2*g)
    (rem : 1/2 + t*g/4 - t^2*R^2/8 ≤ f) : 1/2 < f := by
  nlinarith [mul_lt_mul_of_pos_left hw ht]

theorem tail (f q s t L : ℝ) (hq : 0 < q) (hu : q ≤ 1)
    (hs : 0 < s) (ht : 0 < t) (hw : t*s < L)
    (rem : 1/2 + t*q*s*L/8 - t^2*q^2*s^2/8 ≤ f) :
    1/2 < f := by
  have h : t*q*s < L := by
    apply lt_of_le_of_lt _ hw
    nlinarith [mul_le_mul_of_nonneg_left hu (mul_pos ht hs).le]
  nlinarith [mul_lt_mul_of_pos_left h (show 0 < t*q*s by positivity)]

end ClockWitness
