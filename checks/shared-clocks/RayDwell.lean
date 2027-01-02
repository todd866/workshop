import Mathlib

namespace RayDwell

theorem fold (c : ℝ) (flip : Bool) :
    (if flip then - (if flip then -c else c) else (if flip then -c else c)) = c := by
  cases flip <;> simp

theorem half (c : ℝ) : 0 ≤ if c < 0 then -c else c := by
  split <;> linarith

theorem turns {w p : ℝ} (hw : 0 < w) (hu : w ≤ 20) (hp : 3 ≤ p) :
    1 ≤ 4*(2*p)/w ∧ 64 ≤ 220*(2*p)/w := by
  constructor <;> rw [le_div_iff₀ hw] <;> linarith

theorem window {w t : ℝ} (hw : 3 ≤ |w|) (ht : 64 ≤ t) :
    (2/(|w| * t))^2 ≤ (1/96:ℝ)^2 := by
  have h : 192 ≤ |w| * t := by nlinarith
  have hb : 2/(|w| * t) ≤ 1/96 := by
    rw [div_le_iff₀ (by linarith : 0 < |w| * t)]
    linarith
  exact pow_le_pow_left₀ (by positivity) hb 2

theorem identifies {a e : ℝ} (ha : 3/4 ≤ a) (he : |e| ≤ 1/8) :
    1/2 < a+e := by linarith [(abs_le.mp he).1]

theorem accuracy {e : ℝ} (h : |e| ≤ 3/4*((1/96:ℝ)^2 + 2/100000)) :
    |e| ≤ 1/10000 := by linarith

theorem coupling {b m : ℝ} (hb : 0 ≤ b) (hm : 1/13 ≤ m)
    (h : m*b ≤ 1/100000) : 6*b ≤ 78/100000 := by nlinarith

theorem win {d e f : ℝ} (hd : 1/960 ≤ d) (he : |e| ≤ 78/100000)
    (hf : |f| ≤ 1/10000) :
    2/100000000 < 13*(d+e+f)/100000 := by
  linarith [(abs_le.mp he).1, (abs_le.mp hf).1]

theorem loss {d e f : ℝ} (hd : d ≤ -1/256) (he : |e| ≤ 78/100000)
    (hf : |f| ≤ 1/10000) :
    13*(d+e+f)/800000 < -4/100000000 := by
  linarith [(abs_le.mp he).2, (abs_le.mp hf).2]

end RayDwell
