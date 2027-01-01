import Unification.Signalling.TransferWitness

/-! Private returns across repeated encounters in a fixed resident pool. -/
namespace Unification.Signalling.TransferHorizon
open TransferPrecharge Time

-- On the common path of mass 27/64 neither party can buy a bond.
theorem reset (i j : Time) :
    income i j false false false = 4 ∧ income j i false false false = 4 ∧
    next 1 1 5 (income i j false false false) = early := by
  exact ⟨TransferReceipts.available i j, TransferReceipts.available j i,
    (TransferReceipts.sample i j false false false (TransferReceipts.available i j)).1⟩

-- Only the chosen continuation depends on the action. It is the same
-- for every path giving the same eligible receipt.
theorem choices (i j : Time) (a b c : Bool) (h : 4 < income i j a b c) :
    next 1 1 5 (income i j a b c - 1) = early ∧
    next 1 1 5 (income i j a b c) = early ∧
    income j i a b c ≤ 3 ∧
    ((income i j a b c = 5 ∧ next 1 1 5 (income j i a b c) = middle) ∨
     (income i j a b c = 6 ∧ next 1 1 5 (income j i a b c) = late)) := by
  refine ⟨TransferBond.payer _ h, ?_, ?_, ?_⟩
  · unfold next
    split <;> first | rfl | omega
  · have := TransferPayer.inference i j a b c h
    omega
  · rcases TransferPayer.inference i j a b c h with ⟨h1,h2⟩|⟨h1,h2⟩
    · exact Or.inl ⟨h1, by rw [h2]; decide⟩
    · exact Or.inr ⟨h1, by rw [h2]; decide⟩

-- Difference in bias spans is bounded by residual spread over reset mass.
theorem spanBound (d residual : Nat)
    (h : 64*d ≤ 37*d + 64*residual) : 27*d ≤ 64*residual := by omega

-- Once expected total receipts and expected continuation values are
-- expressed in common units, per-block bounds telescope for any horizon.
theorem telescope (total bias : Nat → Int) (lo hi : Int)
    (zero : total 0 = 0)
    (step : ∀ n, lo ≤ total (n+1)-total n + bias (n+1)-bias n ∧
      total (n+1)-total n + bias (n+1)-bias n ≤ hi) (n : Nat) :
    n*lo ≤ total n + bias n - bias 0 ∧
    total n + bias n - bias 0 ≤ n*hi := by
  induction n with
  | zero => simp [zero]
  | succ n ih =>
    have := step n
    rw [Int.natCast_succ, Int.add_mul, Int.add_mul]
    omega

-- Independent finite-horizon check at the rounded broad pool.
-- Net credits in units of 1/16000. One half-unit is 8000, fee 1512.
def weighted (g : Bool → Bool → Bool → Nat) :=
  27*g false false false + 9*(g true false false + g false true false + g false false true)
    + 3*(g true true false + g true false true + g false true true) + g true true true

def fresh (g : Time → Nat) :=
  66623*g early + 21192*g middle + 12185*g late

def last (i j : Time) := 125*weighted (income i j)

def two (j : Time) := weighted fun a b c =>
  let u := income early j a b c
  let v := income j early a b c
  let i' := next 1 1 5 u
  let j' := next 1 1 5 v
  let reward := 8000*u - (if u > 4 then 1512 else 0)
  let future := if max u v > 4 then 100000*last i' j' else fresh (last i')
  100000*reward + future

theorem reversal :
    fresh (last early) + 1540*100000 < 100000*last early middle ∧
    100000*two middle + 70*100000*6400000 <
      fresh two + 1512*100000*6400000 := by decide

end Unification.Signalling.TransferHorizon
