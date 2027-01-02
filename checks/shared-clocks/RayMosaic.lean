import Mathlib

namespace RayMosaic

def write (s t e : Bool) : Bool × Bool := (s ^^ e, s ^^ t)

theorem inverse (s t e : Bool) : write s (write s t e).1 (write s t e).2 = (t,e) := by
  cases s <;> cases t <;> cases e <;> rfl

theorem exact (s t e : Bool) : (write s t e).1 = s ↔ e = false := by
  cases s <;> cases t <;> cases e <;> decide

theorem tag (s a b c d e : Bool) :
    (a ^^ (a ^^ b ^^ c ^^ d) ^^ s ^^ e) ^^ b ^^ c ^^ d = s ^^ e := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases s <;> cases e <;> rfl

theorem decode (x first majority : Bool) :
    (x ^^ first) ^^ (first ^^ majority) ^^ majority = x := by
  cases x <;> cases first <;> cases majority <;> rfl

theorem singleton (b : ℝ) (h : 1 ≤ b) :
    1/80 ≤ (b-1/16)*1-b*(1-1/8) := by linarith

theorem advance (u p : ℝ) (hu : u ≤ 1/10) (hp : 1/4 ≤ p) :
    1/80 ≤ (1+u-1/16+(p-u)/2)-(1+u) := by linarith

theorem duration {n t : ℝ} (hn : 0 < n) (h : t/(160*n) ≤ n) :
    t ≤ 160*n^2 := by
  rw [div_le_iff₀ (by positivity : 0 < 160*n)] at h
  linarith

theorem lower {n e t p : ℝ} (hn : 0 < n) (he : 0 ≤ e) (hp : 1/96 < p)
    (ht : t ≤ 160*n^2) (h : e ≤ 1/(30720*n^2)) :
    1/192 < p-e*t := by
  rw [le_div_iff₀ (by positivity : 0 < 30720*n^2)] at h
  nlinarith [mul_le_mul_of_nonneg_left ht he]

theorem same {n : ℝ} (hn : 4 ≤ n) :
    1/8 ≤ (n-2)/n*(15/32) := by
  rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith : 0 < n)]
  linarith

theorem race {n e a b : ℝ} (hn : 0 < n) (he : 0 ≤ e)
    (ha : a ≤ 1/n) (hb : e/8 ≤ b) (hs : 0 < a+b) :
    a/(a+b) ≤ 1/(1+n*e/8) := by
  rw [div_le_div_iff₀ hs (by positivity)]
  rw [le_div_iff₀ hn] at ha
  nlinarith [mul_le_mul_of_nonneg_right ha he]

end RayMosaic
