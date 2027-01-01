import Mathlib

/-! Finite inequalities in CLOCK_RAY_INTAKE.md. The dissipative limit
and passage from random phases to these probabilities are on paper. -/
namespace RayIntake
noncomputable section

def e : ℝ := 1/1024
def k : ℝ := 1/8192
def spring (s : ℝ) := (9-s^2)/8

theorem pilot : 54*k ≤ 7*e := by norm_num [k,e]

theorem capture {x b : ℝ} (hx : 1-2*e ≤ x) (hh : x ≤ 1)
    (hb : |b| ≤ e) : 1-e ≤ spring (x+b) ∧ spring (x+b) ≤ 1+e := by
  obtain ⟨hl,hr⟩ := abs_le.mp hb
  unfold spring e at *
  have hp : 0 < x+b := by linarith
  have low : 1-3*(1/1024 : ℝ) ≤ x+b := by linarith
  have high : x+b ≤ 1+(1/1024 : ℝ) := by linarith
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left high hp.le]
  · nlinarith [sq_nonneg (x+b-1)]

theorem totalCost {a b c w l r : ℝ}
    (ha : a ≤ 1+e) (hb : b ≤ 1+e) (hc : c ≤ 1+e)
    (hw : w ≤ 54*k) (hl : l ≤ e) (hr : r ≤ 9*e/2) :
    128*(w+l+a+b+c+r) ≤ 386 := by unfold k e at *; linarith

theorem noPool {a b c : ℝ} (ha : 1-e ≤ a) (hb : 1-e ≤ b) (hc : 1-e ≤ c) :
    388-3*(7/2) < 128*(a+b+c) := by unfold e at *; linarith

theorem initialMount {s t : ℝ} (hs : 3/2 ≤ s) (ht : t ≤ e) :
    spring s + t < 1 := by
  unfold spring e at *
  nlinarith [sq_nonneg (s-3/2)]

theorem starterWork :
    128*(24*k + e + 9/8) < 146 := by norm_num [k,e]

theorem dampedZero {d w : ℝ} (hd : 0 < d) (h : w*d = 0) :
    w = 0 := (mul_eq_zero.mp h).resolve_right hd.ne'

theorem aperture :
    (97/100 : ℝ) ≤ (99/100 : ℝ)^3 ∧ (99/100 : ℝ)^3 ≤ 98/100 := by norm_num

theorem twoHits (p : ℝ) : p+(1-p)*p = 1-(1-p)^2 := by ring

theorem contactBounds :
    39/100 < 1-(1-(25/108-1/200 : ℝ))^2 ∧
    1-(1-(415/3456+1/200 : ℝ))^2 < 1/4 := by norm_num

theorem cleanBatch {a b c : ℝ} (ha : 97/100 ≤ a) (hb : b ≤ 1/1000)
    (hc : c ≤ 1/1000) : 24/25 ≤ a-b-c := by linarith

theorem lowerBranch : (37/100 : ℝ) < (39/100)*(24/25) := by norm_num

def gen (x : ℝ) := 63/100+37/100*x^3

theorem invariant {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 9/10) :
    0 ≤ gen x ∧ gen x ≤ 9/10 := by
  unfold gen
  have h := pow_le_pow_left₀ hx hu 3
  constructor
  · positivity
  · linarith

theorem survivalBarrier (n : ℕ) :
    0 ≤ gen^[n] 0 ∧ gen^[n] 0 ≤ 9/10 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact invariant ih.1 ih.2

def newWeight (b c : ℝ) := 2 + 199*(b+c)

theorem goodLoss {b c : ℝ} (hb : b ≤ 1/1000) (hc : c ≤ 1/1000) :
    (1+newWeight b c)/4 ≤ 199/200 := by unfold newWeight; linarith

theorem badLoss {b c : ℝ} (hb : b ≤ 1/1000) (hc : c ≤ 1/1000) :
    (98/100)*200 + newWeight b c ≤ (199/200)*200 := by
  unfold newWeight
  linarith

theorem firstLineage : (1/27 - 1/1000 : ℝ)*(1/10) > 9/2500 := by norm_num

end
end RayIntake
