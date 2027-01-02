import Mathlib

namespace RayKin

noncomputable def drift (c t : ℝ) := ((c-t)/4-(1-c)/8)/8

theorem ancestry (r u v a : ℝ) (hr : a*(1+r^2) = 2*r) :
    a*((u+v)+(u*r^2+v*r^2)) = 2*(u*r+v*r) := by
  linear_combination (u+v)*hr

theorem gap {p : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1/24) :
    1/5 ≤ (2/3+p*(2/3))/(1+p*(2/3)^2) -
      ((2/3)^2+p)/(1+p*(2/3)^2) := by
  rw [← sub_div, le_div_iff₀ (by positivity)]
  linarith

theorem adjacent {p : ℝ} (hp : 0 ≤ p) :
    2/3 ≤ (2/3+p*(2/3))/(1+p*(2/3)^2) := by
  rw [le_div_iff₀ (by positivity)]
  linarith

theorem sparse {p : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1/24) :
    (1/5+p*(1/5))/(1+p*(1/5)^2) ≤ 1/4 := by
  rw [div_le_iff₀ (by positivity)]
  linarith

theorem favorable {c d t : ℝ} (hc : 2/3 ≤ c) (hd : 1/5 ≤ c-d) (ht : t ≤ d) :
    1/960 ≤ drift c t := by unfold drift; linarith

theorem unfavorable {c t : ℝ} (hc : c ≤ 1/4) (ht : 0 ≤ t) :
    drift c t ≤ -1/256 := by unfold drift; linarith

theorem perturb {m b e : ℝ} (hm : 1/13 ≤ m) (hb : 0 ≤ b)
    (h : m*b ≤ 1/100000) (he : |e| ≤ 6*b) :
    |e| ≤ 78/100000 := by nlinarith

theorem selected {x d e : ℝ} (hd : 1/960 ≤ d) (he : |e| ≤ 78/100000)
    (hs : (x-1/2)/13 = (d+e)/100000) :
    1/2+3/100000000 < x := by linarith [(abs_le.mp he).1]

theorem lost {x d e : ℝ} (hd : d ≤ -1/256) (he : |e| ≤ 78/100000)
    (hs : 8*(x-1/2)/13 = (d+e)/100000) :
    x < 1/2-5/100000000 := by linarith [(abs_le.mp he).2]

end RayKin
