import Unification.Signalling.EchoSymmetry

/-! Balanced squared prediction error for a condition-by-timing contrast. -/
namespace Unification.Signalling.EchoTiming
open Lean.Grind Std
variable {R : Type} [CommRing R]

-- Entries are early ON, late ON, early OFF, late OFF.
-- u,v are free medium effects. m is timing and w is the interaction.
def loss (a b c d u v m w : R) : R :=
  (a-u+m+w)^2 + (b-u-m-w)^2 + (c-v+m-w)^2 + (d-v-m+w)^2

theorem independent_gain (a b c d u v m w y : R)
    (target : 4*y = b-a-d+c) :
    loss a b c d u v m 0 - loss a b c d u v m w = 4*w*(2*y-w) := by
  unfold loss
  grind

theorem age_gain (a b c d u v m w y : R)
    (target : 4*y = b-a+d-c) :
    loss a b c d u v 0 w - loss a b c d u v m w = 4*m*(2*y-m) := by
  unfold loss
  grind

theorem excess (a b c d u v m w y : R)
    (target : 4*y = b-a-d+c) :
    loss a b c d u v m w - loss a b c d u v m y = 4*(w-y)^2 := by
  unfold loss
  grind

theorem transfer (x y f : R) :
    (f*x)*(2*y-f*x) = f*(2*x*y-f*x^2) := by grind

variable [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]

theorem improves (x y f : R) (hf : 0 < f) :
    0 < (f*x)*(2*y-f*x) ↔ f*x^2 < 2*x*y := by
  rw [transfer]
  constructor
  · intro h
    apply Classical.byContradiction
    intro hn
    have := OrderedRing.mul_nonneg (show 0 ≤ f by grind)
      (show 0 ≤ f*x^2-2*x*y by grind)
    grind
  · intro h
    exact OrderedRing.mul_pos hf (show 0 < 2*x*y-f*x^2 by grind)

end Unification.Signalling.EchoTiming
