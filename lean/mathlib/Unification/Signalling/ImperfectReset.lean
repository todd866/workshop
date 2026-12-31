import Unification.Signalling.ContactMemory

/-! A noisy port record carried across rounds. The slip probability
is 1/22 and the price of a thermal bit is one unit. -/
namespace Unification.Signalling.ImperfectReset
open PaidContact

def miss (x : Rat) := (1-x)/22 + x*(21/22)
def update (r g x : Rat) := (1-r)*miss x + r*g
def surplus (b x : Rat) := net (1-miss x) - b*(miss x-x)

theorem contraction (r g x y : Rat) :
    update r g x - update r g y = (1-r)*(10/11)*(x-y) := by
  unfold update miss
  grind

/-- At equilibrium g = 1/z. Clear the denominators before optimising. -/
theorem identity (r g x b z : Rat) (stable : update r g x = x)
    (thermal : z*g=1) :
    2*(1+10*r)*z*(surplus b x+5) = r*(120-b)*(z-2) := by
  unfold surplus net update miss at *
  grind

/-- Integer gaps b have z = 1+2^b. The corresponding coefficient
is uniquely largest at seven. Truncating negative coefficients at
zero for b > 120 can only increase the upper bound. -/
theorem best (b : Nat) (h : b ≠ 7) :
    129*(120-b)*(2^b-1) < 14351*(2^b+1) := by
  by_cases high : 9 ≤ b
  · have small := Nat.mul_le_mul_right (2^b-1)
      (show 129*(120-b) ≤ 129*111 by omega)
    apply Nat.lt_of_le_of_lt small
    apply Nat.lt_of_le_of_lt (Nat.mul_le_mul_left (129*111) (Nat.sub_le (2^b) 1))
    generalize 2^b = t
    omega
  · have few : b=0 ∨ b=1 ∨ b=2 ∨ b=3 ∨ b=4 ∨ b=5 ∨ b=6 ∨ b=8 := by omega
    rcases few with h | h | h | h | h | h | h | h <;> subst b <;> decide

theorem peak : 129*(120-7)*(2^7-1) = 14351*(2^7+1) := by decide

theorem threshold (r g x : Rat) (hr : 0 ≤ r)
    (stable : update r g x = x) (thermal : 129*g=1) :
    0 < surplus 7 x ↔ 1290 < 1451*r := by
  have h := identity r g x 7 129 stable thermal
  constructor
  · intro positive
    have := Rat.mul_nonneg hr (show 0 ≤ surplus 7 x by grind)
    grind
  · intro enough
    apply Classical.byContradiction
    intro bad
    have := Rat.mul_nonneg hr (show 0 ≤ -surplus 7 x by grind)
    grind

theorem contacts : 1451*7 < 1290*8 ∧ 1290*16 < 1451*15 := by decide

end Unification.Signalling.ImperfectReset
