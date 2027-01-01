import Unification.Signalling.EchoOrder

/-! Nearest-neighbour contests and the redraw-count moments they induce. -/
namespace Unification.Signalling.EchoContest
open Lean.Grind Std EchoOrder
variable {R : Type} [CommRing R]

-- First-step equations, scaled by L, 1 and 3L respectively.
def duration (l i : R) := i*(l-i)
def winningTime (l i : R) := i*(l^2-i^2)

theorem interior (l i : R) :
    2*i = (i-1)+(i+1) ∧
    2*duration l i = 2+duration l (i-1)+duration l (i+1) ∧
    2*winningTime l i = 6*i+winningTime l (i-1)+winningTime l (i+1) := by
  unfold duration winningTime
  grind

theorem ends (l : R) :
    duration l 0 = 0 ∧ duration l l = 0 ∧ winningTime l 0 = 0 ∧
    winningTime l l = 0 := by unfold duration winningTime; grind

-- Differences of candidate solutions have constant first differences.
theorem slope (f : Nat → R) (l : Nat)
    (h : ∀ j, j+2 ≤ l → f (j+2) + f j = 2*f (j+1))
    (i : Nat) (hi : i+1 ≤ l) : f (i+1) - f i = f 1 - f 0 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have a := ih (by omega)
    have b := h i hi
    change f (i+2) - f (i+1) = f 1 - f 0
    grind

theorem step (x : R) :
    (x-1)*(x-2)+(x+1)*x = 2*(x*(x-1)+1) := by grind

-- N = 169m+1, r = 39m and L = 130m+1. Initial count r or r+1.
theorem matchBudget (m : R) :
    3*duration (130*m+1) 1 = 13*(30*m) ∧
    13*(39*m)+3 = 3*(169*m+1) ∧
    169*(39*m*(39*m-1)+30*m)+78*(39*m) =
      9*(169*m+1)*(169*m) ∧
    13*(130*m+1) = 10*(169*m+1)+3 := by
  unfold duration
  grind

theorem longPair (m : R) :
    169 * mix (169*m+1) (39*m) (fun x => x*(x-1)) =
    9 * (13*(130*m+1)) * (169*m+1) * ((169*m+1)-1) :=
  (moments (169*m+1) (39*m) (13*(130*m+1)) (by grind) (by grind)).2.1

end Unification.Signalling.EchoContest
#print axioms Unification.Signalling.EchoContest.slope
#print axioms Unification.Signalling.EchoContest.matchBudget
