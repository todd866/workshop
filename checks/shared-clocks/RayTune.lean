import Mathlib

/- Scalar certificates for CLOCK_RAY_TUNE.md. The contact limit,
   calculus bounds, passage times and recurrence argument are written. -/
namespace RayTune
noncomputable section

theorem energyShift (y u v D d : ℝ)
    (h : D + 10*(u+v) + 7/4*d*y = 11) :
    D = 1 + 10*(1-u-v) - 7/4*d*y := by linarith

theorem reverseOffset (x y d : ℝ) (h : x+y = 1) :
    d*x-d = -d*y := by rw [show x = 1-y by linarith]; ring

theorem rateSquare (a b c d f r : ℝ)
    (hn : a^2+b^2+c^2+d^2 = 1) :
    (2*(c*((d-b)*f+d*r)+d*(-(c-a)*f-c*r)))^2 =
      f^2*(4*(a^2+b^2)*(c^2+d^2)-((a-c)^2+(b-d)^2-1)^2) := by
  rw [show (a-c)^2+(b-d)^2 = 1-2*(a*c+b*d) by linarith]
  ring

theorem tangent (y t a b c q : ℝ) (hr : y*(1+t^2) = 1)
    (ht : 0 ≤ t) (hc : 0 ≤ c)
    (ha : a = 2*q-c) (hb : b = a+q^2*c)
    (hq : q^2-2*q*c = 1) : a-b*y ≤ t := by
  apply le_of_mul_le_mul_right _ (show 0 < 1+t^2 by positivity)
  have e : (t-(a-b*y))*(1+t^2) = (t-q)^2*(t+c) := by
    rw [show (t-(a-b*y))*(1+t^2) = (t-a)*(1+t^2)+b*(y*(1+t^2)) by ring,hr,hb,ha]
    linear_combination -t*hq
  nlinarith [show 0 ≤ (t-q)^2*(t+c) by positivity]

theorem margin (y t b d : ℝ) (hy : 0 < y)
    (ht : 0 ≤ t) (hr : y*(1+t^2) = 1) (hd : 11/4 ≤ d)
    (h₁ : y ≤ 4/25 → 79/50*y ≤ b)
    (h₂ : 4/25 ≤ y → y ≤ 2/5 → y+9/100 ≤ b)
    (h₃ : 2/5 ≤ y → y+1/20 ≤ b) :
    7/100 ≤ 7/2*t+12/5*(1-y)-35/2+10*b+105/16*y+7/4*d := by
  rcases le_total y (4/25) with h|h
  · have u := tangent y t (13/4) (25/4) (3/4) 2 hr ht (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
    linarith [h₁ h]
  rcases le_total y (2/5) with k|k
  · have u := tangent y t (14/5) (578/135) (8/15) (5/3) hr ht (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
    linarith [h₂ h k]
  · have u := tangent y t 2 2 0 1 hr ht (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
    linarith [h₃ k]

theorem upperBarrier (y t b d F U : ℝ) (hy : 0 < y)
    (hm : 7/100 ≤ 7/2*t+12/5*(1-y)-35/2+10*b+105/16*y+7/4*d)
    (hf : F ≤ 7/4*y-y*b-21/32*y^2)
    (hu : 1+7/2*y*t+12/5*y*(1-y) ≤ U) :
    1+10*F-7/4*d*y < U := by
  linarith [mul_le_mul_of_nonneg_left hm hy.le]

theorem lowerBarrier (y d gap : ℝ) (hy : 0 < y) (hd : d ≤ 3)
    (hc : 53/10*y ≤ gap) : 7/4*d*y < gap := by
  nlinarith

theorem reverseBlocked (d F U : ℝ) (hd : d ≤ -(11/4))
    (hf : 57/1000 ≤ F) (hu : U ≤ 173/100) :
    U < 1+10*F-7/4*d*(7/200) := by linarith

theorem initialSpeed (y D : ℝ) (hy : 0 ≤ y) (hk : y ≤ 3/50)
    (hd : 1 ≤ D) (hu : D-1 ≤ 29/4*y) :
    3/5*y ≤ 4*y*(1-y)-(D-1)^2 := by
  nlinarith [mul_nonneg (show 0 ≤ 29/4*y-(D-1) by linarith)
      (show 0 ≤ 29/4*y+(D-1) by linarith)]

theorem passage (slow fast : ℝ) (hs : slow ≤ 2/3) (hf : 1/4 ≤ fast) :
    0 < (1/4-3/50)*fast-3/50*slow := by linarith

theorem cumulative (n low high : ℝ) (hn : 0 < n)
    (hl : low ≤ n*(2/3)) (hh : n/4 ≤ high) :
    0 < (1/4-3/50)*high-3/50*low := by linarith

theorem majority (p f r : ℝ) (hp : 49/100 ≤ p) (hp' : p ≤ 1)
    (hf : 3/50 ≤ f) (hr : r ≤ 7/200) :
    10069/20000 ≤ (1-p)*f+p*(1-r) := by
  nlinarith [mul_nonneg (show 0 ≤ 1-p by linarith) (sub_nonneg.mpr hf),
    mul_nonneg (show 0 ≤ p by linarith) (sub_nonneg.mpr hr)]

theorem mismatchBlocksFull (d : ℝ) (h : 1 = 1 + 10*(1-0-1) - 7/4*d*1) :
    d = 0 := by linarith

end
end RayTune
