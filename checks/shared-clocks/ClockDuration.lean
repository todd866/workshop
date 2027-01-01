import Mathlib

namespace ClockDuration

theorem resolvent (x : ℝ) (h : 0 ≤ x) : 1 - x ≤ 1 / (1 + x) := by
  apply (le_div_iff₀ (by linarith : 0 < 1 + x)).2
  nlinarith [sq_nonneg x]

theorem band (w w₀ r r₀ : ℝ) (hw : w ≤ 1.0001*w₀)
    (h : w₀ ≤ 6*r₀) (ht : r₀ ≤ r + 0.0001*w₀) (hr : 0 ≤ r) :
    w ≤ 12*r := by
  linarith

theorem difference (a b c : ℝ) (h : c ≤ 2*a + 4*b)
    (ha : a ≤ 5/100000) (hb : b ≤ 0.0001) :
    0.12*c ≤ 0.000060 := by
  linarith

theorem cross (e : ℝ) (h : e^2 ≤ 36^2 * (0.121:ℝ) * 0.000060) :
    e ≤ 0.1 := by nlinarith

theorem rise (p q : ℝ) (he : 0 < p + q) (hs : p + q ≤ 2*1.121)
    (hr : 0.24 * (2/100000) ≤ p^2-q^2) :
    1.92/100000 ≤ 36*(1-6/100000)*(p-q)/4 := by
  have h : 0.24/100000/1.121 ≤ p-q := by
    apply le_of_mul_le_mul_right _ he
    nlinarith
  linarith

theorem separation (lo hi e f : ℝ) (hl : lo ≤ 1.49 / 100000)
    (hh : 1.92/100000 - e - f ≤ hi)
    (he : e ≤ 0.004/100000) (hf : f ≤ 0.1/100000) :
    0.00000326 ≤ hi-lo := by linarith

theorem cat (x y u v T : ℝ) (hl : x^2+y^2 ≤ 1) (hh : u^2+v^2 ≤ 1)
    (hd : 0.00000326 ≤ y-v) (ht : 0 ≤ T)
    (he : T^2 = 1-((x+u)/2)^2-((y+v)/2)^2) :
    0.00000163 ≤ T := by
  have h : ((y-v)/2)^2 ≤ T^2 := by nlinarith [sq_nonneg (x-u)]
  nlinarith

end ClockDuration
#print axioms ClockDuration.resolvent
#print axioms ClockDuration.band
#print axioms ClockDuration.difference
#print axioms ClockDuration.cross
#print axioms ClockDuration.rise
#print axioms ClockDuration.separation
#print axioms ClockDuration.cat
