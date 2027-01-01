import Mathlib

/- Scalar certificates for CLOCK_RAY_SPLIT.md. Dynamics and the finite
   scheduling argument are separate. Orient the chosen sign positively. -/
namespace RaySplit

noncomputable def solo (x : ℝ) : ℝ := 3 * (1 - x^2) / 8
noncomputable def joint (x y z : ℝ) : ℝ := (9 - (x+y+z)^2) / 8

theorem release (x y z : ℝ) :
    joint x y z - (solo x + solo y + solo z) =
    ((x-y)^2 + (y-z)^2 + (z-x)^2) / 8 := by
  unfold joint solo
  ring

theorem passive (x y z : ℝ) :
    solo x + solo y + solo z ≤ joint x y z := by
  have h := release x y z
  linarith [sq_nonneg (x-y), sq_nonneg (y-z), sq_nonneg (z-x)]

theorem aligned {x y z : ℝ} (hs : 0 < x+y+z)
    (hy : y ≤ 1) (hz : z ≤ 1) (h : joint x y z < 5/8) : 0 < x := by
  unfold joint at h
  by_contra! hx
  have he : x+y+z ≤ 2 := by linarith
  nlinarith [mul_nonneg (sub_nonneg.mpr he) (show 0 ≤ 2+(x+y+z) by linarith)]

theorem afterRelease {a b c x y z : ℝ} (hb : 0 ≤ b+solo y)
    (hc : 0 ≤ c+solo z) (h : a+b+c+joint x y z < 3/8) :
    a+solo x < 3/8 := by
  linarith [passive x y z]

theorem barrier {a x : ℝ} (ha : 0 ≤ a) (h : a+solo x < 3/8) : x ≠ 0 := by
  unfold solo at h
  intro hx
  rw [hx] at h
  linarith

theorem connect (x y : ℝ) :
    joint x y 0 - (solo x + solo y + solo 0) =
    (x^2+y^2-x*y)/4 := by
  unfold joint solo
  ring

theorem cost {x y : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1)
    (hy : 0 ≤ y) (hy' : y ≤ 1) :
    joint x y 0 - (solo x + solo y + solo 0) ≤ 1/4 := by
  rw [connect]
  nlinarith [mul_nonneg (sub_nonneg.mpr hx') (sub_nonneg.mpr hy')]

theorem recruit {x y a b : ℝ} (hx : 0 < x) (hx' : x ≤ 1)
    (hy : 0 < y) (hy' : y ≤ 1)
    (ha : a+solo x < 3/16) (hb : b+solo y < 3/16) :
    0 < x+y+0 ∧ a+b+joint x y 0 < 1 := by
  have h := cost hx.le hx' hy.le hy'
  have he : solo 0 = 3/8 := by norm_num [solo]
  constructor <;> linarith

theorem atBoundary : (3:ℝ)/16+3/16+joint 1 1 0 = 1 := by
  norm_num [joint]

theorem opposite : joint 1 (-1) 0 = 9/8 := by
  norm_num [joint]

end RaySplit
