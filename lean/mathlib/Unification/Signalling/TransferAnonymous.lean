import Unification.Signalling.TransferMixedConsent

namespace Unification.Signalling.TransferAnonymous

open Unification.Signalling.TransferMixedConsent
open Unification.Signalling.TransferSolvency

/-- Payoff to a tie-accepting member facing a strict partner.
The public estimate may differ from the realised continuation. -/
def mixed (own other estimate continuation : Int) : Int :=
  if own ≤ estimate ∧ other < estimate then continuation else own

/-- At the private benchmark, if the averaged state cannot beat both
outside options, agreement can only leave the first member indifferent. -/
theorem private_step (a b v : Int) (h : v ≤ max a b) :
    mixed a b v v = a := by
  unfold mixed
  split <;> omega

theorem private_sum {O : Type} (os : List O) (w a b v : O → Int)
    (h : ∀ o ∈ os, v o ≤ max (a o) (b o)) :
    weightedSum os w (fun o => mixed (a o) (b o) (v o) (v o)) =
      weightedSum os w a := by
  exact weightedSum_congr os w _ _ (fun o ho => private_step _ _ _ (h o ho))

/-- One W in a population of S. The marginal gain against S must
overcome the advantage the S partner gets in their own match. -/
theorem rare (p : Pay) (y : Int) :
    0 < gap p 0 y ↔ p.sw - p.ws < y * (p.ws - p.ss) := by
  rw [decompose, Int.zero_mul]
  omega

theorem rare_loss (p : Pay) (y : Int) (h : p.ws = p.ss) (hs : p.ws < p.sw) :
    gap p 0 y < 0 := by
  rw [decompose, Int.zero_mul, h, Int.sub_self, Int.mul_zero]
  omega

/-- Compare the integer-scaled disclosure frequency with a break-even
fraction by cross multiplication. -/
theorem reveal (hidden known count total : Int) :
    0 < (total-count)*hidden + count*known ↔
      total*(-hidden) < count*(known-hidden) := by
  grind

end Unification.Signalling.TransferAnonymous
