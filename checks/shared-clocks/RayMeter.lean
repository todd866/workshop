import Mathlib

namespace RayMeter
noncomputable section

def q (x y : ℝ) := x^2+y^2-7*x*y/4
def pot (x y : ℝ) := (17*x^2-28*x*y)/15

theorem free (x y : ℝ) : q y (7*y/4-x) = q x y := by unfold q; ring

theorem quiet_pair (x y : ℝ) (h : x^2+y^2 ≤ 240) : q x y ≤ 450 := by
  unfold q
  nlinarith [sq_nonneg (x+y)]

theorem no_wrap (x y : ℝ) (h : q x y ≤ 450) : |7*y/4-x| < 44 := by
  have hh := (free x y).trans_le h
  unfold q at hh
  rw [abs_lt]
  constructor <;> nlinarith [sq_nonneg (8*y-7*(7*y/4-x))]

theorem six (x y : ℝ) :
    (33*x/16-7*y/4)^2+(7*x/4-y)^2+x^2+y^2+(7*y/4-x)^2+(33*y/16-7*x/4)^2 =
    (425*(x+y)^2+5913*(x-y)^2)/512 := by ring

theorem squeeze (x y : ℝ) :
    (5913/480)*q x y ≤ (425*(x+y)^2+5913*(x-y)^2)/512 ∧
    (425*(x+y)^2+5913*(x-y)^2)/512 ≤ (425/32)*q x y := by
  unfold q
  constructor <;> nlinarith [sq_nonneg (x+y), sq_nonneg (x-y)]

theorem ratio : (425/32:ℝ) < (27/25)*(5913/480) := by norm_num

theorem telescope (x y : ℝ) :
    x^2-32/15*q x y = pot y (7*y/4-x)-pot x y := by
  unfold pot q
  ring

theorem boundary (x y : ℝ) : -4*q x y ≤ pot x y ∧ pot x y ≤ 2*q x y := by
  unfold pot q
  constructor
  · nlinarith [sq_nonneg (154*x-133*y)]
  · nlinarith [sq_nonneg (52*x-49*y)]

theorem long_ratio (n : ℝ) (h : 74 ≤ n) :
    32/15*n+6 ≤ 27/25*(32/15*n-6) := by linarith

theorem sum_rule (x : ℕ → ℝ) (h : ∀ i, x (i+2) = 7*x (i+1)/4-x i)
    (hq : ∀ i, q (x i) (x (i+1)) = q (x 0) (x 1)) (n : ℕ) :
    ∑ i ∈ Finset.range n, (x i)^2 =
    n*(32/15)*q (x 0) (x 1) + pot (x n) (x (n+1))-pot (x 0) (x 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Nat.cast_succ]
    have hh := telescope (x n) (x (n+1))
    rw [hq n, ← h n] at hh
    linarith

end
end RayMeter
