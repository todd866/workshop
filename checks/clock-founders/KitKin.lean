import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! KIT_KIN.md. Ordered pair masses. The resource weights are the
endpoints of KitBond.W multiplied by 3360. -/
namespace KitKin
noncomputable section

def u (k x y : ℝ) := (1-k)*(224*x+110*y)
def v (k y z : ℝ) := (225-110*k)*y+140*z
def mean (x y z : ℝ) := 224*x+335*y+140*z
def xx (k x y z : ℝ) := 224*k*x + u k x y ^ 2 / (u k x y + v k y z)
def xy (k x y z : ℝ) := 110*k*y + u k x y * v k y z / (u k x y + v k y z)
def zz (k x y z : ℝ) := v k y z ^ 2 / (u k x y + v k y z)

theorem row_totals (k x y z : ℝ) (h : u k x y + v k y z ≠ 0) :
    xx k x y z + xy k x y z = 224*x+110*y ∧
    xy k x y z + zz k x y z = 225*y+140*z := by
  unfold xx xy zz
  constructor <;> field_simp <;> unfold u v <;> ring

theorem total (k x y z : ℝ) (h : u k x y + v k y z ≠ 0) :
    xx k x y z + 2*xy k x y z + zz k x y z = mean x y z := by
  obtain ⟨h₁,h₂⟩ := row_totals k x y z h
  unfold mean
  linarith

theorem seed {k y z : ℝ} (hk : k < 1) (hy : 0 < y) (hz : 0 ≤ z) :
    0 < xx k 0 y z := by
  have h : 0 < 1-k := by linarith
  have h' : 0 < 225-110*k := by linarith
  unfold xx u v
  rw [mul_zero, zero_add]
  positivity

theorem no_seed (y z : ℝ) : xx 1 0 y z = 0 := by simp [xx,u]

theorem retained_threshold (k : ℝ) : 224*k > 140 ↔ 5/8 < k := by
  constructor <;> intro h <;> linarith

theorem pair_floor {k x y z : ℝ} (hp : 0 < u k x y + v k y z) :
    224*k*x ≤ xx k x y z :=
  le_add_of_nonneg_right (div_nonneg (sq_nonneg _) hp.le)

theorem ceiling {x y z : ℝ} (hm : x+2*y+z = 1) :
    224 - mean x y z = 113*y + 84*z := by unfold mean; linarith

theorem pool_rank (k x y z : ℝ) :
    (xx k x y z - 224*k*x) * zz k x y z = (xy k x y z - 110*k*y)^2 := by
  unfold xx xy zz
  rw [add_sub_cancel_left, add_sub_cancel_left, div_pow, div_mul_div_comm, mul_pow, sq (u k x y + v k y z)]

def poly (k w d : ℝ) :=
  (225*d-w)*(w-110*d)*w*(w-224*k*d) - (224*d-w)*(w-140*d)*(w-110*k*d)^2

theorem cubic (k t : ℝ) :
    poly k (140+224*t) (1+t) =
      (1+t)*(49980000-79968000*k +
      (162170400-215443200*k-85377600*k^2)*t +
      (135098880-143566080*k-85377600*k^2)*t^2 +
      5720064*(1-k)*t^3) := by unfold poly; ring

theorem low_coefficients {k : ℝ} (hk : 0 ≤ k) (hl : k ≤ 3/5) :
    0 < 49980000-79968000*k ∧
    0 < 162170400-215443200*k-85377600*k^2 ∧
    0 < 135098880-143566080*k-85377600*k^2 := by
  have hs := mul_nonneg hk (sub_nonneg.mpr hl)
  refine ⟨?_,?_,?_⟩ <;> nlinarith

theorem high_coefficients {k : ℝ} (hl : 5/8 ≤ k) (hu : k < 1) :
    49980000-79968000*k ≤ 0 ∧
    162170400-215443200*k-85377600*k^2 < 0 ∧ 0 < 5720064*(1-k) := by
  refine ⟨?_,?_,?_⟩ <;> nlinarith [sq_nonneg (k-5/8)]

theorem two_crossings :
    0 < poly (78/125) 140 1 ∧ poly (78/125) 150 1 < 0 ∧
    0 < poly (78/125) 224 1 := by norm_num [poly]

/-- The rare shared type initially loses when it has no joint partner. -/
theorem singleton_decline {y z : ℝ} (hy : 0 < y) (hz : 0 ≤ z) (hn : 2*y+z=1) :
    110*y < y * mean 0 y z := by
  rw [mul_comm (110 : ℝ) y]
  apply mul_lt_mul_of_pos_left _ hy
  unfold mean
  linarith

theorem critical_root : poly (5/8) (8800/53) 1 = 0 := by norm_num [poly]

end
end KitKin
