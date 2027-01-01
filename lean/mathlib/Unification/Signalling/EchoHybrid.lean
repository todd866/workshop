import Unification.Signalling.EchoHistory

/-! A price ceiling for using both the last flag and an alternating phase. -/
namespace Unification.Signalling.EchoHybrid
open Lean.Grind Std
variable {R : Type} [CommRing R]

-- Signed cost differences, phase minus memory, in units of 1/16384.
def onCost (A B s : R) := A - B*s - 1918*s*s
def offCost (A B s : R) := 3326 - 8192*s - onCost A B s

theorem on_diff (A B x y : R) :
    onCost A B x - onCost A B y = (y-x)*(B+1918*(x+y)) := by
  unfold onCost
  grind

theorem off_diff (A B x y : R) :
    offCost A B x - offCost A B y = (y-x)*(8192-B-1918*(x+y)) := by
  unfold offCost onCost
  grind

variable [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]

theorem falling (A B x y : R) (bx : 2052 ≤ B) (by' : B ≤ 2304)
    (lo : 0 ≤ x) (hi : y+y ≤ 1) (ord : x ≤ y) :
    onCost A B y ≤ onCost A B x ∧ offCost A B y ≤ offCost A B x := by
  have one := OrderedRing.mul_nonneg (show 0 ≤ y-x by grind)
    (show 0 ≤ B+1918*(x+y) by grind)
  have two := OrderedRing.mul_nonneg (show 0 ≤ y-x by grind)
    (show 0 ≤ 8192-B-1918*(x+y) by grind)
  have := on_diff A B x y
  have := off_diff A B x y
  grind

-- The two single readers tie at s = 1663/4096. Scale by 4096².
def atTie (A B : Int) := A*4096^2 - B*1663*4096 - 1918*1663^2

theorem peaks :
    10*atTie 1439 2304 = 4*7860038725 ∧
    10*atTie 1313 2052 = 4*6866553925 ∧
    4*7860038725 < (68719476736 : Int) := by decide

-- Nonnegative integer weights allow comparison without division.
-- Each old flag permits its own choice between the two readers.
theorem bound (m0 m1 o0 o1 k : Nat)
    (side : (m1+k ≤ o1 ∧ m0 ≤ o0+k) ∨ (o0+k ≤ m0 ∧ o1 ≤ m1+k)) :
    min (m0+m1) (o0+o1) ≤ min m0 o0 + min m1 o1 + k := by
  omega

end Unification.Signalling.EchoHybrid
