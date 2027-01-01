import Unification.Signalling.TransferWrite

/-! The receiver moves after seeing only its current slot. -/
namespace Unification.Signalling.TransferSeek

-- On a release move left. Otherwise move right with probability a/b.
-- Scale expected motion towards the boundary by 16*b.
def fresh (a b : Int) := 15*a-b
def mature (a b : Int) := 8*(b-a)

theorem inward (a b : Int) :
    (0 < fresh a b ∧ 0 < mature a b) ↔ b < 15*a ∧ a < b := by
  unfold fresh mature
  omega

theorem bestDrift (a b : Int) :
    23*min (fresh a b) (mature a b) ≤ 112*b := by
  unfold fresh mature
  omega

theorem attains : 23*min (fresh 9 23) (mature 9 23) = 112*23 := by decide

-- At a/b = 1/3, write probabilities in forty-eighths.
-- Stationary weights multiplied by 35, with tails cleared separately.
theorem freshFlow (d : Nat) :
    16*15*5^d = 16*3*5^(d+1) := by rw [Nat.pow_succ]; omega

theorem crossFlow : 16*15 = 10*24 := by decide

theorem matureFlow (d : Nat) :
    10*8*3^(d+1) = 10*24*3^d := by rw [Nat.pow_succ]; omega

-- Finite geometric sums give the two omitted tails.
theorem tails (x y : Int) :
    16*(x-1)*5*y + 10*(y-1)*6*x =
    4*(35*x*y-20*y-15*x) := by grind

-- Expected one-slot crossing times from a reflecting endpoint.
-- At fresh slots E = 16/5 + previous/5. At mature slots E = 2 + previous/3.
theorem freshCost (e prev : Int) (unit : Int) (h : 5*e = 16*unit + prev)
    (p : prev ≤ 4*unit) : e ≤ 4*unit := by omega

theorem matureCost (e prev : Int) (unit : Int) (h : 3*e = 6*unit + prev)
    (p : prev ≤ 3*unit) : e ≤ 3*unit := by omega

-- Sampling a fixed-width band from a shifted position can change its
-- number of mature units by at most the position error.
theorem displacement (a b spent n : Nat) (ha : n ≤ a) (hb : n ≤ b) (h : a ≤ b) :
    TransferWrite.write spent (TransferWrite.band a n) ≤
    TransferWrite.write spent (TransferWrite.band b n) + (b-a) := by
  rw [TransferWrite.read a spent n ha, TransferWrite.read b spent n hb]
  omega

end Unification.Signalling.TransferSeek
