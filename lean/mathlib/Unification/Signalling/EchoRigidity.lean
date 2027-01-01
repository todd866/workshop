import Unification.Signalling.EchoReportWindow
import Unification.Signalling.EchoArrivals

/-! A report blocks the remainder of any block no longer than memory.
Before the first report, a failed observation can restart a birth wait. -/
namespace Unification.Signalling.EchoRigidity
open EchoReportWindow

theorem blocked (seen : Nat → Bool) (n s t : Nat) (hit : seen s = true)
    (past : s ≤ t) (live : t < s+n) : quiet seen n t = false := by
  induction n generalizing t with
  | zero => omega
  | succ n ih =>
    by_cases h : t = s
    · subst t
      cases s <;> simp [quiet, hit]
    cases t with
    | zero => omega
    | succ t => simp [quiet, ih t (by omega) (by omega)]

theorem rest_of_block (seen : Nat → Bool) (n start s t : Nat)
    (hit : seen s = true) (hs : start ≤ s) (ht : s ≤ t)
    (last : t < start+n) : quiet seen n t = false :=
  blocked seen n s t hit ht (by omega)

-- Remaining expected open decisions, clearing a common denominator.
-- A block can start with inherited restrictions. Until eligible it spends
-- no open decisions. Once eligible, a silent step keeps it eligible.
theorem absent (mass value futureValue futureCost : Int)
    (birthDrift : mass + futureValue ≤ value)
    (continuation : futureCost ≤ 7312*mass + futureValue) :
    mass + futureCost ≤ 7312*mass + value := by omega

theorem present (mass miss futureCost : Int) (pos : 0 ≤ mass)
    (silence : 1000*miss ≤ 406*mass)
    (continuation : futureCost ≤ 18000*miss) :
    miss + futureCost ≤ 7312*mass := by omega

theorem cap (mass value : Int) (birth : value ≤ 10688*mass) :
    7312*mass + value ≤ 18000*mass := by omega

-- At most one partial block. Counts are scaled by a common denominator,
-- so horizon is the scaled number of generations.
theorem long_memory (horizon blocks opens total : Int)
    (pos : 0 < horizon) (partition : 3000000*blocks ≤ 2*horizon)
    (cost : opens ≤ 18000*blocks)
    (drift : 1000000*total ≤ 4288*horizon + 8834*opens) :
    1000000*total < 4395*horizon := by omega

end Unification.Signalling.EchoRigidity
