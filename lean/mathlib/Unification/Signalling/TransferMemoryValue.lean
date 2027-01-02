import Unification.Signalling.TransferVotes

namespace Unification.Signalling.TransferMemoryValue

open Unification.Signalling.TransferVotes

/-- A recorded tie among successful votes proves eligibility.
One strictly positive margin leaves either rule possible. -/
theorem evidence (t : Bool) :
    (compatible t [0] ↔ t = true) ∧ compatible t [1] := by
  simp [compatible, accepts]

/-- Unnormalised weights for histories with and without a tie. -/
def fixed (a b high low : Int) := (a+b)*(a*high+b*low)
def select (a b high low : Int) := (a*a+2*a*b)*high + b*b*low

theorem premium (a b high low : Int) :
    select a b high low - fixed a b high low = a*b*(high-low) := by
  unfold select fixed
  grind

theorem blind (n d a b high low : Int) :
    n * fixed a b high low + (d-n)*fixed a b high low = d*fixed a b high low := by
  grind

/-- With exactly one tie history, the two possible label orders have
equal weight. Both correct records choose it, both flips lose it, and
a single flip produces a tie resolved in favour of the first label. -/
theorem correct_orders (d e : Int) :
    2*(d-e)*(d-e)+2*e*(d-e) = 2*d*(d-e) := by
  grind

theorem noisy (a b d e high low : Int) :
    d*(a*a*high + b*b*low) + 2*a*b*((d-e)*high + e*low) -
    d*fixed a b high low = a*b*(d-2*e)*(high-low) := by
  unfold fixed
  grind

theorem noisy_gain (a b d e high low : Int)
    (ha : 0 < a) (hb : 0 < b) (he : 2*e < d) (hv : low < high) :
    d*fixed a b high low <
      d*(a*a*high+b*b*low) + 2*a*b*((d-e)*high+e*low) := by
  have := noisy a b d e high low
  have := Int.mul_pos (Int.mul_pos (Int.mul_pos ha hb)
    (show 0 < d-2*e by omega)) (show 0 < high-low by omega)
  omega

/-- With p = n/d, the conditional factor p(1-p)/(1+p)^2
is at most 1/8, with equality at p = 1/3. -/
theorem conditional_gap (n d : Int) :
    (d+n)^2 - 8*n*(d-n) = (d-3*n)^2 := by grind

/-- Multiplying by the qualifying probability cancels (1+p)^2. -/
theorem unconditional_gap (n d : Int) :
    d^2 - 4*n*(d-n) = (d-2*n)^2 := by grind

end Unification.Signalling.TransferMemoryValue
