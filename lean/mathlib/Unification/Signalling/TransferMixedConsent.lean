import Unification.Signalling.TransferExit

namespace Unification.Signalling.TransferMixedConsent

/-- Ordered payoffs, first letter focal. W allows ties, S requires a strict gain.
All payoffs have been scaled by the same positive denominator. -/
structure Pay where
  ww : Int
  ws : Int
  sw : Int
  ss : Int

/-- Compare a W and an S in the same population, without self-matching.
There are x other W members and y other S members besides this pair. -/
def gap (p : Pay) (x y : Int) : Int :=
  (x*p.ww + (y+1)*p.ws) - ((x+1)*p.sw + y*p.ss)

theorem decompose (p : Pay) (x y : Int) :
    gap p x y = x*(p.ww-p.sw) + y*(p.ws-p.ss) + (p.ws-p.sw) := by
  unfold gap
  grind

/-- An exact test for a positive advantage at every interior composition. -/
theorem all_mixtures (p : Pay) (n : Int) (hn : 0 ≤ n) :
    (∀ x y : Int, 0 ≤ x → 0 ≤ y → x+y = n → 0 < gap p x y) ↔
    p.sw-p.ws < n * min (p.ww-p.sw) (p.ws-p.ss) := by
  constructor
  · intro h
    have a := h n 0 hn (by omega) (by omega)
    have b := h 0 n (by omega) hn (by omega)
    rw [decompose, Int.zero_mul] at a b
    by_cases le : p.ww-p.sw ≤ p.ws-p.ss
    · rw [show min (p.ww-p.sw) (p.ws-p.ss) = p.ww-p.sw by omega]
      omega
    · rw [show min (p.ww-p.sw) (p.ws-p.ss) = p.ws-p.ss by omega]
      omega
  · intro h x y hx hy heq
    let m := min (p.ww-p.sw) (p.ws-p.ss)
    have a := Int.mul_nonneg hx (show 0 ≤ p.ww-p.sw-m by unfold m; omega)
    have b := Int.mul_nonneg hy (show 0 ≤ p.ws-p.ss-m by unfold m; omega)
    rw [decompose]
    rw [← heq] at h
    change p.sw-p.ws < (x+y)*m at h
    grind

end Unification.Signalling.TransferMixedConsent
