import Unification.Signalling.EchoSponsor

/-! Read the movement of one unit before choosing a two-decision table.
Amounts below use the conditional laws of EchoContext.two. -/
namespace Unification.Signalling.EchoTariff
open EchoContext

-- Counts out of sixteen. The first unit moves on five masks by mass.
def still (wide : Bool) : Int :=
  4 * (if wide then 11*total .near 1 else 6*total .near 1+5*total .middle 1)

def moved (wide : Bool) : Int :=
  4 * (if wide then 5*total .far 1 else 5*total .middle 1)

theorem amounts :
    still false = 4*524288*4863868659 ∧
    moved false = -4*524288*5766291135 ∧
    still true = 4*524288*19488626289 ∧
    moved true = -4*524288*18512362305 := by
  obtain ⟨a,b,c⟩ := two
  simp only [still, moved, a, b, c]
  decide

-- Quarter units, after dividing the preceding numerators by 4*524288.
-- q/d is the independent cue flip rate. Gain over blind copying, net
-- of the reader cost, is positive on both gates up to 8 percent.
def readGain (wide : Bool) (q d : Int) :=
  if wide then 19488626289*d-38000988594*q-4000000000*d
  else 4863868659*d-10630159794*q-4000000000*d

theorem robust (q d : Int) (pos : 0 < d) (lo : 0 ≤ q) (hi : 25*q ≤ 2*d) :
    0 < readGain false q d ∧ 976263984*d < readGain true q d ∧
    3600000000*d < 3114270720*d + readGain true q d - readGain false q d := by
  simp [readGain] <;> omega

theorem limit_narrow (q d : Int) :
    0 < readGain false q d ↔ 10630159794*q < 863868659*d := by
  simp [readGain]
  omega

-- Noiseless offering advantage at payer share x/d.
theorem offering (x d : Int) :
    3600000000*d < 17739028350*(d-x) ↔
    39420063*x < 31420063*d := by omega

open Lean.Grind Std
variable {R : Type} [CommRing R]

-- Payer fitness p is constant. Passive fitness is p+s*(x-root).
-- The ratio multiplying x-root lies in (0,1) for 0<x, 0<root<1, p>s>0.
theorem proportional (p s x root : R) :
    x*p-root*(p+(1-x)*s*(x-root)) = (x-root)*(p-root*(1-x)*s) := by grind

theorem denominator_gap (p s x root : R) :
    p+(1-x)*s*(x-root) - (p-root*(1-x)*s) = x*(1-x)*s := by grind

end Unification.Signalling.EchoTariff
