import Unification.Signalling.EchoSchedule

/-! Choose whether to complete the vote after reading its first input. -/
namespace Unification.Signalling.EchoTrigger
open Lean.Grind Std EchoReference

-- A single phase has no invariant distinction under all common shifts.
theorem constantGate (f : Phase → Bool)
    (h : ∀ x y, f (x+y) = f x) (x : Phase) : f x = f 0 := by
  simpa using h 0 x

-- A stored reference permits the comparison without an absolute phase.
theorem relativeGate : ∀ x y z : Phase, (x+z = y+z ↔ x = y) := by decide

variable {R : Type} [CommRing R]

-- p is the target mass, s the sum of squared rival masses.
-- A mismatch triggers a vote, subject to independent comparison error e.
def gated (p s e : R) := p + (1-e)*(1-p)*p^2 - e*p*s

theorem rescue (p s e : R) :
    gated p s e - p = p*((1-e)*p*(1-p)-e*s) := by
  unfold gated
  grind

theorem againstVote (p a b c d e : R) :
    gated p (EchoRenew.squares a b c d) e - EchoRenew.vote p a b c d =
    p*((1-e)*EchoRenew.squares a b c d - e*p*(1-p)) := by
  unfold gated EchoRenew.vote
  grind

-- Independent fair comparison errors erase the conditional advantage.
theorem fair (p a b c d e : R) (h : 2*e = 1) :
    2*gated p (EchoRenew.squares a b c d) e =
    p + EchoRenew.vote p a b c d := by
  unfold gated EchoRenew.vote
  grind

end Unification.Signalling.EchoTrigger
