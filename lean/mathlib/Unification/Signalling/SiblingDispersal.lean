import Unification.Signalling.SharingEntry

/-! A founder produces two adjacent copies with the same policy and
parity. Neighbours exchange without inspecting ancestry or policy. -/
namespace Unification.Signalling.SiblingDispersal
open SharingEntry

/-- Each sibling moves with probability d. Both move together with
probability j. Only discordant movement breaks the pair. -/
def separate (d j : Rat) := 2*(d-j)

theorem matched (d j p : Rat) :
    (1-2*d+j)+j+(d-j)*p+(d-j)*p = share (separate d j) p ∧
    (d-j)*p+(d-j)*p = common (separate d j) p := by
  unfold separate share common
  constructor <;> grind

/-- One entry of the contributor offspring matrix. With probability
s an intact pair experiences the same repair history. T is the
resource component of the pooled entry P. S is the individual entry. -/
def give (e s p P S T : Rat) :=
  (1-e)*(s*S+(1-s)*P)+e*(P-T+p*T)

def retain (e p S T : Rat) := S+e*p*T

theorem resident (e s P S T : Rat) :
    give e s 1 P S T = P+(1-e)*s*(S-P) ∧
    give e s 0 P S T = give e s 1 P S T-e*T := by
  unfold give
  constructor <;> grind

/-- The individual contribution to the offspring entry is S-(P-T).
Duplicating the same outcome within a family removes the exchange
benefit. Separation then exposes a strictly positive private cost. -/
theorem contrast (e s p P S T : Rat) :
    give e s p P S T - retain e p S T =
      (1-e)*(1-s)*(P-S)-e*(S-(P-T)) := by
  unfold give retain
  grind

theorem sharedLoss (e p P S T : Rat) (move : 0 < e) (gain : P-T < S) :
    give e 1 p P S T < retain e p S T := by
  have h := contrast e 1 p P S T
  have := Rat.mul_pos move (show 0 < S-(P-T) by grind)
  grind

#print axioms matched
#print axioms resident
#print axioms contrast
#print axioms sharedLoss
end Unification.Signalling.SiblingDispersal
