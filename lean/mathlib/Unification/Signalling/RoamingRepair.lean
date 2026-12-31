import Unification.Signalling.RepairHandoff

/-! Compare whole schedules by moving one idle round between links.
Arguments to connect are failure probabilities at turnover. -/
namespace Unification.Signalling.RoamingRepair
open CycleInheritance CycleExchange

def connect (a b c d : Rat) :=
  (1-a*b)*(1-c)*(1-d) + (1-a)*(1-b)*(c*(1-d)+d*(1-c))

def attempts (a b c d : Rat) := 2*(4-a-b-c-d)

theorem transfer (a b c d : Rat) :
    attempts a (2*b) c d - attempts (2*a) b c d = 2*(a-b) ∧
    connect a (2*b) c d - connect (2*a) b c d =
      (a-b)*(c*(1-d)+d*(1-c)) := by
  unfold connect attempts
  constructor <;> grind

theorem slopeFloor (q c d : Rat) (hc : q ≤ c) (hd : q ≤ d)
    (u : c ≤ 1/2) (v : d ≤ 1/2) :
    2*q*(1-q) ≤ c*(1-d)+d*(1-c) := by
  have := Rat.mul_nonneg (show 0 ≤ c-q by grind) (show 0 ≤ 1-2*d by grind)
  have := Rat.mul_nonneg (show 0 ≤ d-q by grind) (show 0 ≤ 1-2*q by grind)
  grind

/-- Cross-multiply the two real packet thresholds before comparing.
Use the mean probability and mean cost, even for random schedules. -/
theorem comparePrice (s r C : Rat) :
    C*(mixed-r*(1-z))*s^3 - 6*s*(mixed-s^3*(1-z))*r =
    s*(s^2*(mixed-r*(1-z))*(C-6*s) - 6*mixed*(r-s^3)) := by
  grind

#print axioms transfer
#print axioms slopeFloor
#print axioms comparePrice
end Unification.Signalling.RoamingRepair
