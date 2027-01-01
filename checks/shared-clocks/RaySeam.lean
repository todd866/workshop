import Mathlib

/-! CLOCK_RAY_SEAM.md. Mechanical conjugacy, time averages and the
population argument are written in the accompanying note. -/
namespace RaySeam
noncomputable section

theorem loop (a b c d : Bool) :
    ((a ^^ b) ^^ (b ^^ c) ^^ (c ^^ d) ^^ (d ^^ a)) = false := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem reconstruct (a b c x : Bool) :
    (x ^^ (x ^^ a), (x ^^ a) ^^ (x ^^ a ^^ b),
      (x ^^ a ^^ b) ^^ (x ^^ a ^^ b ^^ c)) = (a,b,c) := by
  cases a <;> cases b <;> cases c <;> cases x <;> decide

theorem gate (a b c : ℝ) :
    (12*(a+b+c)+4*(1-(1-a)*(1-b)*(1-c)))/64 =
    (a+b+c)/4-(a*b+b*c+c*a-a*b*c)/16 := by ring

def access (a b c : ℝ) := (a+b+c)/4-(a*b+b*c+c*a-a*b*c)/16
def pass (p : ℝ) := (99/100)^3*(1-(1-p)^2)

theorem fourTypes :
    access (1/6) (1/6) (1/6) = 415/3456 ∧
    access (1/3) (1/6) (1/6) = 137/864 ∧
    access (1/3) (1/3) (1/6) = 169/864 ∧
    access (1/3) (1/3) (1/3) = 25/108 := by norm_num [access]

theorem monotone {x y : ℝ} (h : x ≤ y) (u : y ≤ 1) : pass x ≤ pass y := by
  unfold pass
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have := pow_le_pow_left₀ (show 0 ≤ 1-y by linarith) (show 1-y ≤ 1-x by linarith) 2
  linarith

theorem caps :
    pass (415/3456+1/1000) ≤ 222/1000 ∧
    pass (137/864+1/1000) ≤ 286/1000 ∧
    pass (169/864+1/1000) ≤ 345/1000 ∧
    pass (25/108+1/1000) ≤ 400/1000 := by norm_num [pass]

theorem future :
    2*((29+3*41+3*53+67)/800 + (100 : ℝ)/100000) = 947/1000 := by norm_num

theorem loss :
    (222/1000 : ℝ)*(29/100+947/1000) ≤ (99/100)*(29/100) ∧
    (286/1000 : ℝ)*(41/100+947/1000) ≤ (99/100)*(41/100) ∧
    (345/1000 : ℝ)*(53/100+947/1000) ≤ (99/100)*(53/100) ∧
    (400/1000 : ℝ)*(67/100+947/1000) ≤ (99/100)*(67/100) ∧
    (98/100 : ℝ)*100+947/1000 ≤ (99/100)*100 := by norm_num

theorem drift (w : ℕ → ℝ) (h : ∀ n, w (n+1) ≤ 99/100*w n) (n : ℕ) :
    w n ≤ (99/100)^n*w 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_assoc]
    exact (h n).trans (mul_le_mul_of_nonneg_left ih (by norm_num))

end
end RaySeam
