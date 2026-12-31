import Unification.Signalling.PolarityGrowth

/-! The payoff from changing polarity after one probe. Inputs are event
counts in equally likely audience states. The second audience keeps
its state with probability r/n. Scale expected gains by 2 n times
the common count denominator. -/
namespace Unification.Signalling.AudienceFeedback

theorem extremes :
    PolarityGrowth.payoff 5328 888 149 1 1 = 2*6216 ∧
    PolarityGrowth.payoff 5328 888 149 1 0 = 2*4440 := by decide

def gain (r n x y : Int) : Int :=
  x*(r*(4440-6216-149)+(n-r)*(6216-4440-149)) +
  y*(r*(6216-4440-149)+(n-r)*(4440-6216-149))

theorem contrast (r n x y : Int) :
    gain r n x y = 1776*(2*r-n)*(y-x)-149*n*(x+y) := by
  unfold gain
  grind

def takeIf (b : Bool) (g : Int) : Int := if b then g else 0

/-- Switch after a miss, a match, both or neither. -/
theorem answer_only (r n : Int) (hr : 0 ≤ r) (hn : r ≤ n) (a b : Bool) :
    takeIf a (gain r n 443 495) + takeIf b (gain r n 807 755) ≤ 0 := by
  cases a <;> cases b <;> simp [takeIf, gain] <;> omega

/-- The two conventions give the same answer on the clean input. -/
theorem agreement (r n : Int) (hr : 0 ≤ r) (hn : r ≤ n) :
    gain r n 711 615 ≤ 0 ∧ gain r n 1789 1885 ≤ 0 := by
  unfold gain
  omega

theorem conflict (r n : Int) :
    (0 < gain r n 1061 1365 ↔ 361474*n < 539904*(2*r-n)) ∧
    (0 < gain r n 1439 1135 ↔ 383526*n < 539904*(n-2*r)) := by
  unfold gain
  omega

def policy (r n : Int) (a b c d : Bool) : Int :=
  takeIf a (gain r n 711 615) + takeIf b (gain r n 1789 1885) +
  takeIf c (gain r n 1061 1365) + takeIf d (gain r n 1439 1135)

/-- With a persistent audience, a single switch flag reaches the optimum. -/
theorem persistent :
    policy 1 1 false false true false = 178430 ∧
    ∀ a b c d, policy 1 1 a b c d ≤ 178430 := by decide

theorem two_misses : gain 1 1 (443*443) (495*495) = 20876350 := by decide

/-- At full persistence, a switch pays at price c exactly when this
contrast exceeds the charge. Counts may be rescaled by a common factor. -/
def profitable (c x y : Int) : Prop := c*(x+y) < 1776*(y-x)

/-- The best event after deleting a raw input compares the response
with the old first-bit rule. The best full event is a conflict miss. -/
theorem raw_window (c : Int) (hc : 0 ≤ c) :
    (profitable c 1061 1365 ∧
      ¬ profitable c (1789+1061) (1885+1365) ∧
      ¬ profitable c (711+1439) (615+1135) ∧
      ¬ profitable c (711+1789) (615+1885) ∧
      ¬ profitable c (1061+1439) (1365+1135)) ↔
    117 ≤ c ∧ c ≤ 222 := by
  unfold profitable
  omega

end Unification.Signalling.AudienceFeedback
