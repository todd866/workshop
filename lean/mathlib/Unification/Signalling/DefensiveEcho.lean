import Std

/-! Mean-field persistence of a corrective response after its input ends. -/
namespace Unification.Signalling.DefensiveEcho
open Lean.Grind Std
variable {R : Type} [CommRing R]

def vote (p : R) := p^3+3*p^2*(1-p)
def step (c a m : R) := (1-a)*m+a*vote (c*m)

theorem cancel (w m : R) : w-m*w = (1-m)*w := by grind

theorem threshold (c a m : R) :
    8*(step c a m-m) = a*m*((9*c-8)-c*(4*c*m-3)^2) := by
  unfold step vote
  grind

theorem difference (x y : R) :
    vote y - vote x =
      (y-x)*(2*x*(1-x)+2*y*(1-y)+x*(1-y)+y*(1-x)) := by
  unfold vote
  grind

theorem roots {c a m : R} (hc : 10*c = 9) :
    500*(step c a m-m) = a*m*(27*m-20)*(25-27*m) := by
  unfold step vote
  grind

variable [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]

theorem decay {c a m : R} (hc : 0 ≤ c) (low : 9*c < 8)
    (ha : 0 < a) (hm : 0 < m) : step c a m < m := by
  have h := threshold c a m
  have sq : 0 ≤ (4*c*m-3)^2 := by
    by_cases e : 0 ≤ 4*c*m-3
    · have z := OrderedRing.mul_nonneg e e
      grind
    · have j : 0 ≤ -(4*c*m-3) := by grind
      have z := OrderedRing.mul_nonneg j j
      grind
  have q := OrderedRing.mul_nonneg hc sq
  have p := OrderedRing.mul_pos (OrderedRing.mul_pos ha hm)
    (show 0 < c*(4*c*m-3)^2-(9*c-8) by grind)
  grind

theorem monotone {x y : R} (hx : 0 ≤ x) (h : x ≤ y) (hy : y ≤ 1) :
    vote x ≤ vote y := by
  have e := difference x y
  have x' : 0 ≤ 1-x := by grind
  have y' : 0 ≤ 1-y := by grind
  have j : 0 ≤ y := by grind
  have p := OrderedRing.mul_nonneg hx x'
  have q := OrderedRing.mul_nonneg j y'
  have r := OrderedRing.mul_nonneg hx y'
  have s := OrderedRing.mul_nonneg j x'
  have t := OrderedRing.mul_nonneg (show 0 ≤ y-x by grind)
    (show 0 ≤ 2*x*(1-x)+2*y*(1-y)+x*(1-y)+y*(1-x) by grind)
  grind

end Unification.Signalling.DefensiveEcho
#print axioms Unification.Signalling.DefensiveEcho.decay
