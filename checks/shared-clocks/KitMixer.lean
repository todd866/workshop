import Mathlib

namespace KitMixer

theorem conservation (x y : ℤ) :
    (x+y)^2 + (x-y)^2 = 2*(x^2+y^2) := by ring

theorem match_sign (x y : ℤ) (hx : x = 1 ∨ x = -1) (hy : y = 1 ∨ y = -1) :
    (x+y)^2 = if x = y then 4 else 0 := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> decide

theorem hardware (a b m : ℕ) (h : a+b = 2*m+1) :
    a*b ≤ m*(m+1) ∧ (a*b = m*(m+1) → a = m ∨ a = m+1) := by
  rcases lt_trichotomy a m with hl|he|hg
  · have : a*b < m*(m+1) := by
      nlinarith [congrArg (a * ·) h, Nat.mul_lt_mul_of_pos_left
        (show a+1 < m+1 by omega) (show 0 < m-a by omega)]
    omega
  · subst a
    have : b=m+1 := by omega
    subst b
    simp
  · by_cases e : a=m+1
    · have : b=m := by omega
      subst b
      simp [e, Nat.mul_comm]
    · have : a*b < m*(m+1) := by
        nlinarith [congrArg (a * ·) h,
          Nat.mul_lt_mul_of_pos_left (show m+1 < a by omega) (show 0 < a-m by omega)]
      omega

theorem coverage (a b : ℕ) :
    Nat.lcm (2*a) (2*b) * Nat.gcd a b = 2*(a*b) := by
  rw [Nat.lcm_mul_left]
  rw [mul_assoc, mul_comm (Nat.lcm a b), Nat.gcd_mul_lcm]

def work (a b x y : ℤ) := 2*(x*y+(a-x)*(b-y))

theorem energy (a b x y : ℤ) :
    work a b x y = a*b+(2*x-a)*(2*y-b) := by unfold work; ring

theorem perfect (a b x y : ℤ) (ha : 0 < a) (hb : 0 < b)
    (hx : 0 ≤ x ∧ x ≤ a) (hy : 0 ≤ y ∧ y ≤ b) :
    work a b x y = 2*a*b ↔ (x=0 ∧ y=0) ∨ (x=a ∧ y=b) := by
  unfold work
  constructor
  · intro h
    have k : x*(b-y)=0 ∧ (a-x)*y=0 := by
      have p := mul_nonneg hx.1 (sub_nonneg.mpr hy.2)
      have q := mul_nonneg (sub_nonneg.mpr hx.2) hy.1
      constructor <;> nlinarith
    simp only [mul_eq_zero] at k
    omega
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> ring

theorem increment (a b x y : ℤ) :
    work a b (x+1) y - work a b x y = 2*(2*y-b) := by unfold work; ring

theorem best_reply (a b x y : ℤ) (ha : 0 < a)
    (hx : 0 ≤ x ∧ x ≤ a) (hy : 0 ≤ y ∧ y ≤ b)
    (uneven : b=a+1)
    (left : (x<a → 2*y≤b) ∧ (0<x → b≤2*y))
    (right : (y<b → 2*x≤a) ∧ (0<y → a≤2*x)) :
    (x=0 ∧ y=0) ∨ (x=a ∧ y=b) := by omega

end KitMixer

namespace KitMixer

theorem loss (a b x y : ℤ) :
    2*a*b - work a b x y = 2*(x*(b-y)+(a-x)*y) := by unfold work; ring

theorem local_incentive (old new fee : ℤ) (hf : 0 ≤ fee ∧ fee < 2)
    (he : 2 ≤ new-old) : old < new-fee := by omega

end KitMixer

namespace KitMixer

noncomputable def average (a b x y : ℤ) (r : ℝ) :=
  (1+r)*work a b x y + (1-r)*work a b x (b-y)

theorem phase_average (a b x y : ℤ) (r : ℝ) :
    average a b x y r = 2*a*b + 2*r*(2*x-a)*(2*y-b) := by
  unfold average
  rw [energy, energy]
  push_cast
  ring

end KitMixer
