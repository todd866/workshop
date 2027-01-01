import Unification.Signalling.TransferFixation

/-! Integer inequalities for smoothing a hidden rearrangement. -/
namespace Unification.Signalling.TransferMasking

-- The two lists of unordered pairs have equal endpoint counts (E,M,L).
theorem endpoints :
    (2*2+3, 3+5, 5+2*1) = (7, 2*4, 7) ∧
    2+3+5+1 = (7+4 : Nat) := by decide

-- The early/late row contains three disjoint fair subdistributions.
-- Coordinates are (004,104,014,013,206) with reward in whole units.
theorem split :
    (28,15,9,9,3) =
    (4+4+20, 4+11, 4+4+1, 4+5, 0+3) ∧
    10*99*99 > (8*100*100 : Nat) := by decide

-- The central probability after two additional fair trials has factor
-- (k+1)/(k+2) when k is even. This is the induction slack.
theorem centralSlack (k : Nat) :
    (k+1)*(k+3)+1 = (k+2)*(k+2) := by grind

-- One-step shift bound for equal denominators after clearing fractions.
theorem centralStep (k a b : Nat) (h : (k+1)*a*a ≤ b*b) :
    (k+3)*((k+1)*a)*((k+1)*a) ≤ ((k+2)*b)*((k+2)*b) := by
  calc
    _ = ((k+1)*(k+3))*((k+1)*a*a) := by grind
    _ ≤ ((k+2)*(k+2))*(b*b) := Nat.mul_le_mul (by have := centralSlack k; omega) h
    _ = _ := by grind

-- Parent shares when the second table earns an additional g.
theorem separation (a t g : Int) : a*(t+g)-a*t = a*g := by grind

-- Conditional census variance plus the noise of the earnings ratio,
-- in units of 1/(10000 N) for d ≤ 1/100.
theorem censusBound (sampling earnings : Nat) (hs : sampling ≤ 2500)
    (he : earnings ≤ 2) : sampling + earnings ≤ 10000 := by omega

end Unification.Signalling.TransferMasking
