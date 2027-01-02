import Mathlib

namespace RayTether

theorem spring (a b v w : ℝ) :
    v*(b-a)+w*(a-b)+(a-b)*(v-w) = 0 := by ring

theorem movingFrame (v w c : ℝ) :
    (v-c)^2+(w-c)^2 = v^2+w^2-2*c*(v+w)+2*c^2 := by ring

theorem span {x E D : ℝ} (hs : x^2 ≤ 2*D*E) (he : D*E ≤ 1/32768) :
    |x| ≤ 1/128 := by nlinarith [sq_abs x]

theorem engage (x y r : ℝ) (h : x-y = r) :
    (x-y-r)^2 = 0 := by rw [h]; ring

theorem approach {d t a b : ℝ} (hd : 0 < d)
    (ht : (2*Real.pi + 2*b)/d < t) (ha : -2*b ≤ a) :
    2*Real.pi < t*d+a := by
  linarith [(div_lt_iff₀ hd).mp ht]

theorem filter {p x y : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1/2)
    (hx : x ≤ 1/128) (hy : y ≤ 1/128) :
    p*x+y/2 ≤ 1/128 := by nlinarith

theorem power {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1)
    (hd : |x-y| ≤ 1/64) : 2/3*x^2-1/48 ≤ 2/3*y^2 := by
  have h : |(x-y)*(x+y)| ≤ 1/64*2 := by
    rw [abs_mul]
    exact mul_le_mul hd (by linarith [abs_add_le x y]) (abs_nonneg _) (by norm_num)
  nlinarith [(abs_le.mp h).2]

theorem mean {v : ℝ} (h : 5/4 ≤ v) (h' : v ≤ 27/20) :
    3*(2/9+1/48)*(v+1/128)/(v-1/128) ≤ 1/(1+v^2/8) := by
  have hh : v^2 ≤ (27/20:ℝ)^2 := by nlinarith
  have h1 : 3*(2/9+1/48)*(v+1/128)/(v-1/128) ≤ 4/5 := by
    rw [div_le_iff₀ (by linarith : 0 < v-1/128)]
    linarith
  apply h1.trans
  rw [le_div_iff₀ (by positivity : 0 < 1+v^2/8)]
  linarith

theorem capacity {v : ℝ} (h : 5/4 ≤ v) :
    (2/9+1/48)/(v-1/128) < 2/9 := by
  rw [div_lt_iff₀ (by linarith : 0 < v-1/128)]
  linarith

theorem debt {dt ideal actual arc v : ℝ} (hv : 5/4 ≤ v)
    (ht : dt ≤ arc/(v-1/128))
    (hp : ideal/(v+1/128)-dt/48 ≤ actual)
    (hd : (2/9+1/48)*(v+1/128)/(v-1/128)*arc-ideal ≤
      (2/9+1/48)*(v+1/128)/(v-1/128)) :
    2/9*dt-actual ≤ 2/9 := by
  have h := (div_le_div_iff_of_pos_right (show 0 < v+1/128 by linarith)).mpr hd
  have hx : ((2/9+1/48)*(v+1/128)/(v-1/128)*arc-ideal)/(v+1/128) =
      (2/9+1/48)*(arc/(v-1/128))-ideal/(v+1/128) := by
    have l : v+1/128 ≠ 0 := by linarith
    have r : v-1/128 ≠ 0 := by linarith
    field_simp
  have hy : ((2/9+1/48)*(v+1/128)/(v-1/128))/(v+1/128) = (2/9+1/48)/(v-1/128) := by
    have l : v+1/128 ≠ 0 := by linarith
    field_simp
  rw [hx, hy] at h
  linarith [capacity hv]

theorem order {v t : ℝ} (hv : 6/5 ≤ v) (ht : |t| ≤ 1/128) :
    0 < v+t := by linarith [(abs_le.mp ht).1]

theorem conflict {b c m : ℝ} (hc : b/m < c) (hb : c < b) :
    0 < c-b/m ∧ 0 < b-c := by
  exact ⟨sub_pos.mpr hc, sub_pos.mpr hb⟩

theorem outage {p : ℝ} (h : p ≤ (3/128:ℝ)^2) :
    3*(2/3-p) > 3*(2/9:ℝ) := by linarith

theorem selection {b c r w : ℝ}
    (eq : w = (b-c)*r-c* (1-r)) : 0 < w ↔ c < b*r := by
  constructor <;> intro hw <;> nlinarith

end RayTether
