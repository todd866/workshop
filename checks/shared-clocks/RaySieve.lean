import Mathlib

namespace RaySieve

noncomputable def capped (n : ℕ) (p : ℝ) :=
  2-(1-p)^(n-1)*(2+((n:ℝ)-2)*p)

theorem area (p r : ℝ) (hl : 31415/10000 < p) (hu : p < 3142/1000)
    (hr : 0 < r) (hs : r^2=15) :
    1/170 < 80*p/(11025*r) ∧ 80*p/(11025*r) < 589/100000 := by
  have ha : 3872/1000 < r := by nlinarith
  have hb : r < 3873/1000 := by nlinarith
  rw [lt_div_iff₀ (by positivity : 0 < 11025*r), div_lt_iff₀ (by positivity : 0 < 11025*r)]
  constructor <;> linarith

theorem cap194 : capped 194 (589/100000) < 999/1000 := by norm_num [capped]
theorem cap208 : 10529/10000 < capped 208 (1/170) := by norm_num [capped]
set_option exponentiation.threshold 1024

theorem cap560 : 18047/10000 < capped 560 (1/170) := by norm_num [capped]
theorem cap800 : 193/100 < capped 800 (1/170) := by norm_num [capped]

theorem offspring (one two t : ℝ) :
    one*t+two*(1-(1-t)^2) = (one+2*two-two*t)*t := by ring

theorem lower (one two t m : ℝ) (ht : 0 ≤ t) (hm : t ≤ m) (hu : two ≤ 1) :
    (one+2*two-m)*t ≤ one*t+two*(1-(1-t)^2) := by
  rw [offspring]
  exact mul_le_mul_of_nonneg_right (by nlinarith) ht

theorem preview (m : ℝ) (h : 10529/10000 ≤ m) :
    1/5000 ≤ (19/20)*(m-1/5000)*(1/5000) := by linarith

theorem blind560 (m a : ℝ) (hm : m < 1/10000) (ha : 7/12 < a) :
    1 < (19/20)*(18047/10000-m)*a := by nlinarith

theorem blind800 (m a : ℝ) (hm : m < 3/25) (ha : 7/12 < a) :
    1 < (19/20)*(193/100-m)*a := by nlinarith

theorem founder (p : ℝ) (hp : 1/170 < p) : 1/360 < 4*p*(3/25) := by linarith

theorem price (n : ℝ) (hn : n ≤ 800) : n*40+7300 ≤ 39300 := by linarith

end RaySieve
