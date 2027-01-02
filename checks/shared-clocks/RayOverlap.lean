import Mathlib

namespace RayOverlap

theorem duration {w p : ℝ} (hw : 3 ≤ w) (hp : p ≤ 22/7) :
    444*(2*p)/w ≤ 940 := by
  rw [div_le_iff₀ (by linarith : 0 < w)]
  linarith

theorem gate (x y r q : ℝ) :
    r*q*(x-y)+q*r*(y-x)=0 := by ring

theorem asymmetric (x y r q : ℝ) :
    r*(x-y)+q*(y-x)=(r-q)*(x-y) := by ring

theorem exposure {z : ℝ} (hz : z ≤ 940*(1+1/200000)/1000000000) :
    z ≤ 1/1000000 := by linarith

theorem disagreement {b m z : ℝ} (hb : 0 ≤ b) (hm : 1/13 ≤ m)
    (hz : z ≤ 1/1000000) (h : m*b ≤ 1/200000+2*z) :
    b ≤ 91/1000000 := by nlinarith

theorem budget {b z e : ℝ} (hb : b ≤ 91/1000000) (hz : z ≤ 1/1000000)
    (he : |e| ≤ 6*b + 2*z + 1/10000) :
    |e| ≤ 648/1000000 := by linarith

theorem gain {p d e : ℝ} (hd : 1/960 ≤ d) (he : |e| ≤ 648/1000000)
    (hp : (p-1/2)/13 = (d+e)/200000) :
    1/2+25/1000000000 < p := by linarith [(abs_le.mp he).1]

theorem loss {p d e : ℝ} (hd : d ≤ -1/256) (he : |e| ≤ 648/1000000)
    (hp : 8*(p-1/2)/13 = (d+e)/200000) :
    p < 1/2-25/1000000000 := by linarith [(abs_le.mp he).2]

end RayOverlap
