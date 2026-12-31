import Unification.Signalling.NeutralRepair

/-! One change of the idle edge during a four-edge repair window.
The two continuing edges stop at first success across both windows. -/
namespace Unification.Signalling.RepairHandoff
open LocalRepair

def combined (a b : Rat) := a + (1-a)*b

/-- Both continuing edges and either short edge, or exactly one
continuing edge and both short edges. -/
def keep (a b : Rat) :=
  let s := combined a b
  s*s*(1-(1-a)*(1-b)) + 2*s*(1-s)*a*b

def spend (a b : Rat) := 4*combined a b + 2*a + 2*b

theorem gain (a b : Rat) :
    let s := combined a b
    keep a b - s^3 = 2*s*(1-s)*a*b ∧
    spend a b - 6*s = 2*a*b ∧
    s^3 - s*s*b = s*s*a*(1-b) := by
  simp only [keep,spend,combined]
  constructor
  · grind
  · constructor <;> grind

/-- Three policies with the same total number of available rounds.
The last loses the outgoing bond, after paying for its attempts. -/
def bracket (a b F G H : Rat) : Prop :=
  let s := combined a b
  let c := spend a b
  score (F-1) (s^3) (6*s) ≤ 0 ∧ 0 < score F (s^3) (6*s) ∧
  score (G-1) (keep a b) c ≤ 0 ∧ 0 < score G (keep a b) c ∧
  score (H-1) (s*s*b) c ≤ 0 ∧ 0 < score H (s*s*b) c

theorem shortWindow : bracket (3/4) (3/4) 1263 965 3373 := by unfold bracket; decide +kernel
theorem longWindow : bracket (255/256) (255/256) 184 245 274 := by unfold bracket; decide +kernel

#print axioms gain
#print axioms shortWindow
#print axioms longWindow
end Unification.Signalling.RepairHandoff
