import Mathlib

namespace RayCapital

theorem benchmark : (1:ℝ)-7/20-(1-2*(7/20))*(1/4)-1/64 = 179/320 := by norm_num

theorem variance (p : ℝ) : p*(1-p) ≤ 1/4 := by
  nlinarith [sq_nonneg (p-1/2)]

theorem four (u : ℝ) :
    (2*7+2*(-5)-2*(69/100))*u = 4*(131/200)*u := by ring

theorem mean :
    (537600000:ℝ)*(3/4480)*(131/200) = 235800 ∧
    (537600000:ℝ)*(3/4480)*(31/100) = 111600 := by norm_num

theorem liquid (drift err : ℝ) (h : -1 ≤ drift) (e : |err| < 78000) :
    1 < 78600+drift+err := by linarith [(abs_lt.mp e).1]

theorem endow (err : ℝ) (h : |err| < 78000) :
    (2:ℝ)*(78600+39300) < 78600+235800+err := by linarith [(abs_lt.mp h).1]

theorem union_bound (p q : ℝ) (h : p*78000^2 ≤ 537600000/4)
    (g : q*78000^2 ≤ 537600000/4) : 19/20 < 1-p-q := by linarith

theorem gap (drift err : ℝ) (h : drift ≤ 111600)
    (e : 2*(78600+39300) ≤ 78600+drift+err) : 45600 ≤ err := by linarith

theorem subcritical (p : ℝ) (h : p*45600^2 ≤ 537600000/4) : 2*p < 13/100 := by
  linarith

theorem thinning (p m r : ℝ) (hp : 0 ≤ p) (hu : p ≤ 1)
    (hm : p ≤ m) (hr : 19/20 ≤ r) :
    (19/20)*(2-m)*p ≤ r*(1-(1-p)^2) := by
  have ht : 0 ≤ 1-(1-p)^2 := by nlinarith
  nlinarith [mul_nonneg (sub_nonneg.mpr hr) ht]

theorem growth (m a : ℝ) (hm : m < 26/133) (ha : 7/12 < a) :
    1 < (19/20)*(2-m)*a := by nlinarith

theorem noise_floor (p : ℝ) (hl : 0 ≤ p) (hu : p ≤ 1) :
    (19/20)*p ≤ (19/20)*(1-(1-p)^2) := by nlinarith

theorem overlap_upper (p r : ℝ) (hl : 0 < p) (hu : p < 7/2)
    (hr : 0 < r) (hs : r^2=3) : 1-3*r/(4*p) < 2/3 := by
  have h : 5/3 < r := by nlinarith
  rw [sub_lt_comm, lt_div_iff₀ (by linarith : 0 < 4*p)]
  linarith

theorem grandchildren (q a : ℝ) (hq : 0 ≤ q) (hu : q ≤ 213/200)
    (ha : a ≤ 2/3) : q^2*a < 4/5 := by
  have h := mul_le_mul_of_nonneg_left ha (sq_nonneg q)
  nlinarith

end RayCapital
