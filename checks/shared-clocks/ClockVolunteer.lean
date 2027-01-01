import Mathlib

namespace ClockVolunteer
open Finset

-- m volunteers and h clockwise volunteers among two clockwise producers.
def ways (m : ℕ) : ℕ :=
  ∑ h ∈ range 3, ∑ t ∈ range 6,
    if h ≤ m ∧ 1 ≤ t ∧ t ≤ 4 ∧ 2 ≤ t+h ∧ t+h ≤ 2+m then
      Nat.choose 2 h * Nat.choose 3 (m-h) * Nat.choose 5 t else 0

theorem table : ∀ m : Fin 6,
    15 * ways m.val = (5 + 4*m.val - m.val*(m.val-1)/2) *
      (30 * Nat.choose 5 m.val) := by decide

def success (m : ℚ) := (5 + 4*m - m*(m-1)/2)/15

theorem marginal (m : ℚ) : success (m+1) - success m = (4-m)/15 := by
  unfold success
  ring

def weighted (p : ℚ) (m : ℕ) :=
  (Nat.choose 4 m : ℚ) * p^m * (1-p)^(4-m)

theorem independent (p : ℚ) :
    (∑ m ∈ range 5, weighted p m * (success (m+1) - success m)) =
      4*(1-p)/15 := by
  simp only [marginal, weighted, sum_range_succ, sum_range_zero]
  norm_num [Nat.choose]
  ring

def gain (p r : ℚ) := (r * (success 5 - success 0) +
  (1-r) * (4*(1-p)/15))/60 - 1/450

theorem formula (p r : ℚ) :
    gain p r = (10*r + 4*(1-r)*(1-p) - 2)/900 := by
  unfold gain success
  ring

theorem random (p : ℚ) : 0 < gain p 0 ↔ p < 1/2 := by
  rw [formula]; constructor <;> intro h <;> linarith

theorem critical (r : ℚ) : 0 < gain 1 r ↔ 1/5 < r := by
  rw [formula]; constructor <;> intro h <;> linarith

theorem uniform (p : ℚ) (h : p ≤ 1) : 1/1800 ≤ gain p (1/4) := by
  rw [formula]; linarith

theorem finite (p e : ℚ) (h : p ≤ 1) (he : -2*332/(5*300000) ≤ e) :
    0 < gain p (1/4) + e := by
  linarith [uniform p h]

theorem no_overshoot (p w : ℚ) (hp : 0 ≤ p) (ht : p ≤ 1) (hw : 1/10 ≤ w) :
    |(p + p*(1-p)*gain p 0 / w) - 1/2| ≤ |p-1/2| := by
  have hw' : 0 < w := by linarith
  have e : p + p*(1-p)*gain p 0 / w - 1/2 = (p-1/2)*(1-p*(1-p)/(225*w)) := by
    rw [formula]
    field_simp
    ring
  have h1 : 0 ≤ p*(1-p) := mul_nonneg hp (by linarith)
  have h2 : p*(1-p)/(225*w) ≤ 1 := by
    rw [div_le_iff₀ (by positivity : 0 < 225*w)]
    nlinarith [sq_nonneg p]
  rw [e, abs_mul, abs_of_nonneg (sub_nonneg.mpr h2)]
  exact mul_le_of_le_one_right (abs_nonneg _) (sub_le_self _ (by positivity))

end ClockVolunteer

namespace ClockVolunteer
def upgrade (p r : ℚ) := (r/6+(1-r)*((3/5)*2*p*(1-p)/6))/60 - 1/900

theorem upgrade_sign (p : ℚ) :
    0 < upgrade p (1/4) ↔ 1/6 < p*(1-p) := by
  unfold upgrade
  constructor <;> intro h <;> nlinarith

theorem upgrade_rare (r : ℚ) : 0 < upgrade 0 r ↔ 2/5 < r := by
  unfold upgrade
  constructor <;> intro h <;> linarith

theorem high_copy (p r : ℚ) (lo : 0 ≤ p) (hi : p ≤ 1)
    (hr : 2/5 < r) (ht : r ≤ 1) : 0 < upgrade p r := by
  have h := (upgrade_rare r).mpr hr
  unfold upgrade at *
  have : 0 ≤ (1-r)*((3/5)*2*p*(1-p)/6) := by
    have : 0 ≤ 1-p := by linarith
    have : 0 ≤ 1-r := by linarith
    positivity
  linarith
end ClockVolunteer
