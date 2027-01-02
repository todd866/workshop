import Mathlib

namespace RayDuet

theorem ports (a b x y : ℝ) (h : a^2+b^2=1) :
    (a*x+b*y)^2 + (a*y-b*x)^2 = x^2+y^2 := by
  linear_combination (x^2+y^2)*h

theorem separate (u v e f d : ℝ) (gap : 2*d < v-u)
    (he : |e| ≤ d) (hf : |f| ≤ d) : u+e < v+f := by
  linarith [(abs_le.mp he).2, (abs_le.mp hf).1]

theorem bound (a b d : ℝ) (h : a^2+b^2=1) (hd : 0 ≤ d)
    (hb : d ≤ b) (hg : d ≤ a-b) : 5*d^2 ≤ 1 := by
  nlinarith [mul_nonneg (show 0 ≤ a-2*d by linarith) (show 0 ≤ a+2*d by linarith),
    mul_nonneg (sub_nonneg.mpr hb) (show 0 ≤ b+d by linarith)]

theorem unique (a b d : ℝ) (h : a^2+b^2=1) (hd : 0 ≤ d)
    (hb : d ≤ b) (hg : d ≤ a-b) (he : 5*d^2=1) : a=2*d ∧ b=d := by
  have ha : 2*d ≤ a := by linarith
  have hh : b^2 ≥ d^2 := by nlinarith
  have eq : a=2*d := by
    by_contra! hn
    nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hn)]
  constructor <;> linarith

theorem collision (a b d : ℝ) (h : a^2+b^2=1) (hd : 0 ≤ d)
    (he : 1 ≤ 5*d^2) : b ≤ d ∨ a-b ≤ d := by
  by_contra! hn
  have eq := le_antisymm (bound a b d h hd hn.1.le hn.2.le) he
  exact hn.1.ne (unique a b d h hd hn.1.le hn.2.le eq).2.symm

theorem attain (d : ℝ) (he : 5*d^2=1) :
    (2*d)^2+d^2=1 ∧ min d (2*d-d)=d := by
  constructor
  · nlinarith
  · rw [show 2*d-d=d by ring, min_self]

noncomputable def gain (q g : ℝ) := (1-2*q)*g-3/128

theorem full (q : ℝ) : 0 < gain q (3/32) ↔ q < 3/8 := by
  unfold gain
  constructor <;> intro h <;> linarith

theorem partial_loss (q g : ℝ) (lo : 1/3 ≤ q) (hi : q ≤ 1/2)
    (h : g ≤ 3/64) : gain q g ≤ -(1/128) := by
  unfold gain
  nlinarith [mul_nonneg (show 0 ≤ 1-2*q by linarith) (show 0 ≤ 3/64-g by linarith)]

theorem shield_margin (q : ℝ) : gain q (3/32) - gain q (39/512) =
    (1-2*q)*9/512 := by unfold gain; ring

end RayDuet
