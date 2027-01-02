import Mathlib

namespace RayFringe
open Real

theorem offset (x y r : ℝ) : (y+r)-(x+r)=y-x := by ring

theorem chord (t : ℝ) (ht : 0 ≤ t) (hu : t ≤ π/2) (hp : π^2 < 10) :
    (2/5)*t^2 ≤ sin t ^ 2 ∧ (1-t^2/3)*t^2 ≤ sin t ^ 2 := by
  have hj := Real.mul_le_sin ht hu
  have hp0 := Real.pi_pos
  rw [div_mul_eq_mul_div, div_le_iff₀ hp0] at hj
  constructor
  · have h := pow_le_pow_left₀ (by linarith : 0 ≤ 2*t) hj 2
    nlinarith [mul_nonneg (sq_nonneg (sin t)) (sub_nonneg.mpr hp.le)]
  · have h := Real.sin_ge_sub_cube ht
    nlinarith [sq_nonneg (sin t-t), mul_nonneg ht (sub_nonneg.mpr h)]

theorem recover (a b y : ℝ) (m : ℤ) (ha : |a| < 11) (hb : |b| < 11)
    (hy : |y| ≤ 105/2) (he : b-a+y/4=105*m) : y=4*(a-b) := by
  obtain ⟨l,r⟩ := abs_lt.mp ha
  obtain ⟨u,v⟩ := abs_lt.mp hb
  obtain ⟨s,t⟩ := abs_le.mp hy
  have h0 : (-1:ℝ) < m ∧ (m:ℝ) < 1 := by constructor <;> linarith
  have h1 : (-1:ℤ) < m ∧ m < 1 := by exact_mod_cast h0
  have h2 : m=0 := by omega
  rw [h2, Int.cast_zero] at he
  linarith

theorem lift (a b : ℝ) :
    let y := 4*(a-b)
    (y-a)^2+y^2-7*(y-a)*y/4=4*(a^2+b^2-7*a*b/4) := by
  dsimp
  ring

theorem difference (x y : ℝ) :
    (y-x)^2 ≤ 16/15*(x^2+y^2-7*x*y/4) := by nlinarith [sq_nonneg (x+y)]

theorem small_pair (a b : ℝ) (h : (24/25)*(a^2+b^2) ≤ 133/3) :
    4*(a^2+b^2-7*a*b/4) ≤ 450 := by nlinarith [sq_nonneg (a+b)]

theorem bootstrap (q : ℝ) (h : (17/20)*(5913/1920)*q ≤ 133) : q ≤ 51 := by
  linarith

theorem slopes (z : ℝ) : (z ≤ 111 → 24/25 ≤ 1-z/3300) ∧
    (z ≤ 480 → 17/20 ≤ 1-z/3300) ∧ (z ≤ 55 → 49/50 ≤ 1-z/3300) := by
  constructor
  · intro; linarith
  constructor <;> intro <;> linarith

theorem area_ratio (t : ℝ) (h : t^2 = 6375/5913) : t/(49/50) < 27/25 := by
  nlinarith

end RayFringe
