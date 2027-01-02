import Mathlib

namespace RayRephase

theorem shifts (l a b c t : ℝ) :
    (a+t-l) = (a-l)+t ∧
    (b-t-(a+t)) = (b-a)-2*t ∧
    (c-(b-t)) = (c-b)+t := by
  constructor
  · ring
  · constructor <;> ring

theorem repair {e : ℝ} (he : e ≤ 10) :
    200 ≤ 1000-e*2*40 := by linarith

theorem opportunity {p : ℝ} (hp : p ≤ 10*(2/100)) :
    4/5 ≤ 1-p := by linarith

theorem random_phase {p : ℝ}
    (h : p ≤ 12*((1/3)^4+2/100)+12*((1/3)^6+2/100)) :
    7/20 < 1-p := by linarith

theorem roll {p q : ℝ} (hp : 0 ≤ p) (hq : 7/20 ≤ q) :
    p*7/20 ≤ p*q := by nlinarith

theorem retain {w : ℝ} (h : w ≤ 11982) : w < 12000 := by linarith

theorem refresh {p : ℝ} (hp : 17/100 ≤ p) :
    79/1000 ≤ p*(6202768/13286025) := by linarith

theorem selection {x y : ℝ}
    (h : 79/1000*(1-x)+(99/100)*x ≤ y) :
    79/89 + (911/1000)*(x-79/89) ≤ y := by linarith

end RayRephase
