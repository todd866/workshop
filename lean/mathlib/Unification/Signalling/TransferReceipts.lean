import Unification.Signalling.TransferConvention

/-! Local receipts for estimating an alternative to continued contact. -/
namespace Unification.Signalling.TransferReceipts
open TransferPrecharge Time

theorem sample (i j : Time) (a b c : Bool) :
    income i j a b c = 4 →
    next 1 1 5 (income i j a b c) = early ∧ income j i a b c ≤ 4 := by
  cases i <;> cases j <;> cases a <;> cases b <;> cases c <;> decide

theorem available (i j : Time) : income i j false false false = 4 := by
  cases i <;> cases j <;> decide

-- The charge is in half-units. Only two sole-finder flags are needed.
-- Scale scores by 96.
def score (j : Time) (a b c : Bool) : Int :=
  let own := hits early a b c
  let other := hits j a b c
  15 - (if takeHalf own.1 other.1 = 2 then 60 else 0)
     - (if takeHalf own.2.1 other.2.1 = 2 then 32 else 0)

theorem bounded (j : Time) (a b c : Bool) :
    -77 ≤ score j a b c ∧ score j a b c ≤ 15 := by
  cases j <;> cases a <;> cases b <;> cases c <;> decide

-- f=1/4, path probabilities in units of 1/64.
def mean64 (j : Time) : Int :=
  let g := score j
  27*g false false false + 9*(g true false false + g false true false + g false false true)
  + 3*(g true true false + g true false true + g false true true) + g true true true

theorem localValue (e m l : Int) :
    e*mean64 early + m*mean64 middle + l*mean64 late = 192*(5*e-2*l) := by
  have he : mean64 early = 960 := by decide
  have hm : mean64 middle = 0 := by decide
  have hl : mean64 late = -384 := by decide
  rw [he, hm, hl]
  omega

-- All quantities in a common scale. The previous invariant gives
-- distance ≤ 1/500 and mistaken pair mass ≤ 1/6000.
theorem separation (D H B P scale : Nat)
    (near : 500*D ≤ scale) (errors : 6000*H ≤ scale)
    (price : 2000*P = 189*scale) :
    (20*100000*B ≤ 20*9250*scale + 7*100000*(D+H) →
      10000*B + 12*scale ≤ 10000*P) ∧
    (20*9648*scale ≤ 20*100000*B + 7*100000*(D+H) →
      10000*P + 12*scale ≤ 10000*B) ∧
    (20*9249*scale ≤ 20*100000*B + 7*100000*(D+H) →
      10000*P + 12*scale ≤ 10000*B + 625*scale) := by omega

theorem drift : 27*12*2000 ≥ 64*10000 := by decide

theorem exponent : 2*22000000 = 11*2000^2 := by decide

-- The first sixteen terms of exp(11) suffice for the two tails.
def partialSum : Nat → Nat
  | 0 => 1
  | n+1 => (n+1)*partialSum n + 11^(n+1)

def factorial : Nat → Nat
  | 0 => 1
  | n+1 => (n+1)*factorial n

theorem twoTails : 24000 * factorial 15 < partialSum 15 := by decide

-- If at most 1/12000 of readers choose an incorrect policy,
-- at most 1/6000 of pairs can contain one, even after sorting.
theorem affected (bad pairs touched : Nat)
    (rate : 12000*bad ≤ 2*pairs) (cover : touched ≤ bad) :
    6000*touched ≤ pairs := by omega

end Unification.Signalling.TransferReceipts
