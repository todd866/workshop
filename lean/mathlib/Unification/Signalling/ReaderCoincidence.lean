import Unification.Signalling.ReaderNoise

/-! Conditional coincidence under an idle shared channel. -/
namespace Unification.Signalling.ReaderCoincidence
open Lean.Grind Std
variable {R : Type} [CommRing R]

def both (joint single idle : R) := joint+single*idle

theorem unchanged (joint single idle : R) :
    both joint single idle + single*(1-idle) = joint+single := by
  unfold both
  grind

theorem fixedMix (base marginal z : R) :
    base+(marginal-base)*z = (1-z)*base+z*marginal := by grind

/-- For a fixed marginal contrast d and coincidence contrast h. -/
theorem ranking (d h partner : R) :
    (2*d-h)*partner - (2*d-2*h)*partner = h*partner := by
  have a := Unification.Signalling.ReaderNoise.rare (d-h) (d-h) h partner
  grind

/- The forward fall of the contrast is A-B. Its two terms shrink at
different rates. Once nonpositive it stays negative. -/
variable [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]

theorem turn {A B x y : R} (hx : 0 ≤ x) (gap : 0 < y-x)
    (b : 0 < B) (stop : A-B ≤ 0) :
    x*A-y*B < 0 := by
  have p := OrderedRing.mul_pos gap b
  have q := OrderedRing.mul_le_mul_of_nonneg_left stop hx
  grind

theorem control {base marginal z : R} (hb : 0 < base) (hm : 0 < marginal)
    (hz : 0 ≤ z) (hu : z ≤ 1) :
    0 < base+(marginal-base)*z := by
  rw [fixedMix]
  have h := OrderedRing.mul_nonneg (show 0 ≤ 1-z by grind) (le_of_lt hb)
  by_cases e : z = 0
  · subst z
    grind
  · have p := OrderedRing.mul_pos (show 0 < z by grind) hm
    grind

end Unification.Signalling.ReaderCoincidence
#print axioms Unification.Signalling.ReaderCoincidence.turn
