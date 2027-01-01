import Unification.Signalling.EchoExpiry

/-! Passive loss between writing and first use, and at every later interval. -/
namespace Unification.Signalling.EchoTurnover
open Lean.Grind Std
variable {R : Type} [CommRing R]

-- Stationary mass of a live record and its environment-weighted contrast.
theorem balance (s q r live corr : R)
    (hl : live = s*(q+(1-q)*live))
    (hc : corr = s*r*(q+(1-q)*corr)) :
    (1-(1-q)*s)*live = s*q ∧
    (1-(1-q)*s*r)*corr = s*r*q := by
  constructor <;> grind

-- Scaled score s*(A/(1-b*s) - B/(1-u*s)).
def numerator (A B b u s : R) := s*(A*(1-u*s)-B*(1-b*s))
def denom (b u s : R) := (1-b*s)*(1-u*s)

theorem compare (A B b u s t : R) :
    numerator A B b u t * denom b u s - numerator A B b u s * denom b u t =
    (t-s)*(A*(1-u*s)*(1-u*t)-B*(1-b*s)*(1-b*t)) := by
  unfold numerator denom
  grind

theorem falling (u b s t : R) :
    (1-u*s)*(1-b*t)-(1-u*t)*(1-b*s) = (t-s)*(u-b) := by grind

-- A record survives when any one independent copy survives.
theorem extraCopy (miss alive : R) :
    (1-miss*(1-alive))-(1-miss) = miss*alive := by grind

-- Two copies with a common cause of loss versus independent loss.
theorem redundancy (s : R) :
    (1-(1-s)^2)-s = s*(1-s) := by grind

-- If earlier beneficial terms shrink faster than later harmful ones,
-- a nonpositive marginal return cannot become positive again.
theorem noReturn (good bad nextGood nextBad scale den : Nat)
    (hd : 0 < den)
    (hg : den*nextGood ≤ scale*good) (hb : scale*bad ≤ den*nextBad)
    (h : good ≤ bad) : nextGood ≤ nextBad :=
  Nat.le_of_mul_le_mul_left (Nat.le_trans hg (Nat.le_trans (Nat.mul_le_mul_left scale h) hb)) hd

-- With s=1/m² and n=m^(2L+1), the expected number surviving at L
-- is m and at L+1 is 1/m. These are the cleared-denominator identities.
theorem window (m L : Nat) :
    m^(2*L+1) = m*(m^2)^L ∧ m*m^(2*L+1) = (m^2)^(L+1) := by
  have h : m^(2*L+1) = m*(m^2)^L := by
    rw [Nat.pow_succ, Nat.pow_mul, Nat.mul_comm]
  refine ⟨h, ?_⟩
  rw [h, ← Nat.mul_assoc, ← Nat.pow_two, Nat.pow_succ (m^2) L, Nat.mul_comm]

end Unification.Signalling.EchoTurnover
