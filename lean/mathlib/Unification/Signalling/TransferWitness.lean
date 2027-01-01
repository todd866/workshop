import Unification.Signalling.TransferReceipts

/-! A local observation of retention can distinguish two established policies. -/
namespace Unification.Signalling.TransferWitness
open TransferPrecharge Time

-- A reader earning three cannot pay. A funded continuation can
-- therefore have come only from a five earner.
theorem source (i j : Time) (a b c : Bool) :
    income i j a b c = 3 → 4 < income j i a b c → income j i a b c = 5 := by
  have h := TransferPayer.inference j i a b c
  omega

-- After a marker the observer is early. Count opportunities for the
-- partner to demonstrate its five-earner rule in units of 1/64.
def opportunity (j : Time) (a b c : Bool) : Nat :=
  if income early j a b c = 3 ∧ income j early a b c = 5 then 1 else 0

def weight (j : Time) : Nat :=
  let g := opportunity j
  27*g false false false + 9*(g true false false + g false true false + g false false true)
  + 3*(g true true false + g true false true + g false true true) + g true true true

theorem opportunityCounts :
    weight early = 0 ∧ weight middle = 3 ∧ weight late = 12 := by decide

-- Pool size ≥ 5/8. At most 1/12000 of all readers err.
theorem stray : 12*8*40000 ≤ 64*5*12000 := by decide

-- The score m+4l at the centre exceeds 69/100. Bound its
-- deterioration by (4*8/5)*(1/500 + 1/6000).
theorem poolFloor : 69*5*6000 ≥ 67*5*6000 + 100*4*8*13 := by decide

-- Trial lower bound (27/64)*(3/64*0.67 - 1/40000) minus a
-- recording error allowance of 1/40000.
theorem broad :
    27*(3*67*40000 - 64*100) ≥ 64*64*100*(13*40 + 1) := by decide

-- At least three false marks among 1152 trials. Union bound.
theorem narrowTail :
    1152*1151*1150*12000 < 6*20000^3 := by decide

-- At most two successes at conditional rate at least 13/1000.
-- Factor out 987^1150 from the first three binomial terms.
set_option exponentiation.threshold 1200 in
theorem broadTail :
    12000 * 987^1150 * (987^2 + 1152*13*987 + (576*1151)*13^2)
      < 1000^1152 := by decide

-- A saturating count on four states suffices.
def tick (n : Nat) (mark : Bool) := min 3 (n + if mark then 1 else 0)

theorem saturate (n : Nat) (mark : Bool) :
    tick (min 3 n) mark = min 3 (n + if mark then 1 else 0) := by
  cases mark <;> simp [tick] <;> omega

end Unification.Signalling.TransferWitness
