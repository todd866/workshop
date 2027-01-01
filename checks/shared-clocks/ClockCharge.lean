import Mathlib

namespace ClockCharge

theorem weights (p : ℝ) (hp : 0 < p) :
    ((2*p)^2 - p^2) / ((2*p)^2 + p^2) = 3/5 := by
  have h : (2*p)^2+p^2 ≠ 0 := by positivity
  rw [div_eq_iff h]
  ring

theorem two_inverses (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (4/(1+a) + 1/(1+b))/5 - (1/(1+a) + 4/(1+b))/5 =
      3*(b-a)/(5*(1+a)*(1+b)) := by
  have h : 1+a ≠ 0 := by positivity
  have k : 1+b ≠ 0 := by positivity
  field_simp
  ring

theorem phase_margin (d s : ℝ) (hl : (9/20)*(0.05-2*0.05^2)/1.1 ≤ d)
    (hu : d ≤ 9/80) (hs : d-d^3/6 ≤ s) :
    0.018 < s := by
  have hc : d^3 ≤ (9/80:ℝ)^3 := pow_le_pow_left₀ (by linarith) hu 3
  linarith

theorem hadamard (c s : ℝ) :
    ((1+c)/2)*((1-c)/2) - (s/2)^2 = (1-c^2-s^2)/4 := by ring

theorem pt (s t : ℝ) :
    t*t - (s/2)^2 = (t-s/2)*(t+s/2) := by ring

theorem unit_axes : (9999/10001:ℝ)^2+(200/10001:ℝ)^2 = 1 := by norm_num

theorem classical (x z u v : ℝ) (hx : |x| ≤ 1) (hz : |z| ≤ 1)
    (hu : |u| ≤ 1) (hv : |v| ≤ 1) :
    x*(u+v)+z*(u-v) ≤ 2 := by
  obtain ⟨h1,h2⟩ := abs_le.mp hx
  obtain ⟨h3,h4⟩ := abs_le.mp hz
  obtain ⟨h5,h6⟩ := abs_le.mp hu
  obtain ⟨h7,h8⟩ := abs_le.mp hv
  rcases le_total (u+v) 0 with ha | ha <;>
    rcases le_total (u-v) 0 with hb | hb <;> nlinarith

theorem bell (s : ℝ) (hs : 0.018 ≤ s) :
    2.0003 < 2*(9999+200*s)/10001 := by linarith

end ClockCharge
#print axioms ClockCharge.weights
#print axioms ClockCharge.two_inverses
#print axioms ClockCharge.phase_margin
#print axioms ClockCharge.hadamard
#print axioms ClockCharge.pt
#print axioms ClockCharge.unit_axes
#print axioms ClockCharge.classical
#print axioms ClockCharge.bell
