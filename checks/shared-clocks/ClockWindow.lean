import Mathlib
namespace ClockWindow

-- Differential multiplier identity for -y'' + V y = k² y.
theorem virial (f fp fpp fppp y p r V Vp K : ℝ) (h : r = (V-K)*y) :
    fp*(p^2+(K-V)*y^2)+f*(2*p*r-Vp*y^2+2*(K-V)*y*p)
    -fpp*y*p-fp*(p^2+y*r)+fppp*y^2/2+fpp*y*p =
    (2*fp*(K-V)-f*Vp+fppp/2)*y^2 := by rw [h]; ring

theorem cube (v K L : ℝ) (hv : v ≠ 0) :
    2*(3*v^2)*(K-L/v^2)-v^3*(-2*L/v^3)+6/2 =
      6*K*v^2-4*L+3 := by field_simp; ring

theorem weight (v : ℝ) (hv : 0 < v) (hle : v ≤ 1) :
    (1-v^2)/2 ≤ 1/v-1 ∧ 1/v-1 ≤ 1/v^3-1 := by
  constructor
  · field_simp
    nlinarith [mul_nonneg (sq_nonneg (1-v)) (show 0 ≤ v+2 by linarith)]
  · field_simp
    nlinarith [mul_nonneg hv.le (show 0 ≤ 1-v^2 by nlinarith)]

theorem cost (K L m w t : ℝ) (hk : 0 < K)
    (h : 6*K*m=2*K+4*L-3) (hw : (1-m)/2 ≤ w)
    (ht : K*w ≤ 8*t) : K-L ≤ 24*t := by
  nlinarith [mul_le_mul_of_nonneg_left hw hk.le]

theorem packing (x y n W : ℝ) (h : x*y^2 ≤ W^3) (hn : n ≤ x) :
    n*y^2 ≤ W^3 := by
  exact le_trans (mul_le_mul_of_nonneg_right hn (sq_nonneg y)) h

theorem squeeze (x y : ℝ) :
    2*x*y ≤ x^2+y^2 := by nlinarith [sq_nonneg (x-y)]

theorem window (d w e z : ℝ)
    (he : |e| ≤ w/2 + z) (h : d=w+e) :
    w/2-z ≤ d ∧ d ≤ 3*w/2+z := by
  constructor <;> linarith [(abs_le.mp he).1,(abs_le.mp he).2]
theorem turning (k l : ℝ) (hk : 0 < k) (hl : 0 ≤ l) (hle : l ≤ k) :
    1-l/k ≤ (k^2-l^2)/k^2 := by
  field_simp
  nlinarith [mul_nonneg hl (sub_nonneg.mpr hle)]

theorem cell_count (n k Δ r : ℝ) (hn : 0 ≤ n) (hk : 0 < k)
    (hΔ : r^2 = Δ) (h : n*k^2 ≤ Δ*r) :
    n^2*k^4 ≤ Δ^3 := by
  calc
    _ = (n*k^2)^2 := by ring
    _ ≤ (Δ*r)^2 := by gcongr
    _ = Δ^3 := by rw [mul_pow,hΔ]; ring
end ClockWindow
