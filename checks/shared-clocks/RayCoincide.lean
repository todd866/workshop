import Mathlib

/-! RayCoincide. The generator reduction is supplied in the note. -/
namespace RayCoincide
noncomputable section

theorem perturb (u xx xf fx ff : ℝ) :
    (1-u)*(xf-ff)+(1-u)*(fx-ff)+u*(xx-ff)-((xf-ff)+(fx-ff)) =
    u*(xx-xf-fx+ff) := by ring

theorem invisible (u x f : ℝ) : u*(x-x-f+f) = 0 := by ring

theorem square (a b : ℝ) : a*a-a*b-b*a+b*b = (a-b)^2 := by ring

def rate (s k u : ℝ) := u*s/(1-u*k)

theorem solve {s k u f : ℝ} (h : f = s+u*f*k) (hp : 0 < 1-u*k) :
    u*f = rate s k u := by
  unfold rate
  rw [eq_div_iff hp.ne']
  linear_combination u*h

theorem cost (p j : ℝ) : 2*p-(2*(p-j)+j) = j := by ring

theorem denom {k u : ℝ} (hk : 0 < k) (h : k < 1) (hu : u ≤ 1) :
    0 < 1-u*k := by nlinarith

theorem belowChord {s k u : ℝ} (hs : 0 < s) (hk : 0 < k)
    (h : k < 1) (hu : 0 < u) (hv : u < 1) :
    rate s k u < u*rate s k 1 := by
  have a := denom hk h hv.le
  have b := denom hk h le_rfl
  unfold rate
  rw [← mul_div_assoc, div_lt_div_iff₀ a b]
  linarith [mul_pos (mul_pos (mul_pos hu hs) hk) (sub_pos.mpr hv)]

theorem endpoints {s k u : ℝ} (c : ℝ) (hs : 0 < s) (hk : 0 < k)
    (h : k < 1) (hu : 0 < u) (hv : u < 1) :
    rate s k u - c*u < max 0 (rate s k 1 - c) := by
  have a := belowChord hs hk h hu hv
  rcases le_total (rate s k 1) c with hz | hz
  · exact lt_of_lt_of_le (by nlinarith : rate s k u - c*u < 0) (le_max_left ..)
  · exact lt_of_lt_of_le (by nlinarith : rate s k u - c*u < rate s k 1 - c) (le_max_right ..)

theorem threshold {s k u c : ℝ} (hk : 0 < k) (h : k < 1)
    (hu : 0 < u) (hv : u ≤ 1) (hc : 0 < c) :
    0 < rate s k u - c*u ↔ (c-s)/(c*k) < u := by
  rw [sub_pos, rate, lt_div_iff₀ (denom hk h hv), div_lt_iff₀ (mul_pos hc hk)]
  rw [show c*u*(1-u*k) = u*(c-c*k*u) by ring, mul_lt_mul_iff_right₀ hu]
  constructor <;> intro a <;> linarith

theorem invasion {j c a : ℝ} (hj : 0 < j) :
    0 < a*((j-c)/2)+(1-a)*(-c/2) ↔ c/j < a := by
  rw [div_lt_iff₀ hj]
  constructor <;> intro h <;> linarith

end
end RayCoincide
