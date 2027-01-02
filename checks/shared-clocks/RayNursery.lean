import Mathlib

namespace RayNursery

theorem undo (x z : ℝ) : x+z-x=z := by ring

theorem translate_error (c x z : ℝ) : (c+x)+z-c=x+z := by ring

theorem quadratic (x y : ℝ) :
    x^2+y^2-7*x*y/4 = (x-7*y/8)^2+15*y^2/64 := by ring

theorem binary (p : ℝ) : 1-(1-p)^2=(2-p)*p := by ring

theorem amplify (p m : ℝ) (hp : 0 ≤ p) (hm : p ≤ m) :
    (2-m)*p ≤ 1-(1-p)^2 := by nlinarith

theorem average_bound (p r : ℝ) (h : 78/25 < p) (hr : r^2=3) :
    7/12 < 1-3*r/(4*p) := by
  have hu : r < 26/15 := by nlinarith
  rw [lt_sub_comm, div_lt_iff₀ (by linarith : 0 < 4*p)]
  linarith

theorem growth (m a : ℝ) (hm : m < 2/7) (ha : 7/12 < a) :
    1 < (2-m)*a := by nlinarith

theorem dyadic (M : ℕ → ℝ) (a : ℝ) (ha : 0 ≤ a) (h1 : a ≤ M 1)
    (h : ∀ n, M n ^ 2 ≤ M (2*n)) (j : ℕ) : a^(2^j) ≤ M (2^j) := by
  induction j with
  | zero => simpa using h1
  | succ j ih =>
    rw [pow_succ, pow_mul]
    exact (pow_le_pow_left₀ (by positivity) ih 2).trans (by rw [mul_comm]; exact h _)

theorem contradiction (m a : ℝ) (hm : m < 2/7) (ha : 7/12 < a)
    (B : ℝ) (h : ∀ j : ℕ, ((2-m)*a)^(2^j) ≤ B) : False := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt B (growth m a hm ha)
  have ht : n ≤ 2^n := (Nat.lt_two_pow_self (n := n)).le
  exact (not_lt.mpr (h n)) (hn.trans_le (pow_le_pow_right₀ (growth m a hm ha).le ht))

theorem two_losses (p : ℝ) (hp : 1/16 ≤ p) : 1-p^2 ≤ 255/256 := by nlinarith

end RayNursery
