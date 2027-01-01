import Unification.Signalling.ReaderRepertoire

/-! Sharing a cue in a group competing by proportional reproduction. -/
namespace Unification.Signalling.ReaderReuse
open Lean.Grind Std
variable {R : Type} [CommRing R]

def total (g base gain fee : R) := g*(base+gain)-fee

theorem amortise (g base gain fee : R) :
    total g base gain fee - g*base = g*gain-fee := by
  unfold total
  grind

theorem linear (g base gain fee : R) :
    total g base gain (g*fee) = g*total 1 base gain fee := by
  unfold total
  grind

/-- With up and down transition probabilities, z is the preceding
geometric power and q is the resident to variant fitness ratio. -/
theorem harmonic {up down q : R} (z : R) (balance : up*q = down) :
    up*((1-z*q*q)-(1-z*q)) + down*((1-z)-(1-z*q)) = 0 := by
  rw [← balance]
  grind

variable [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]

theorem ceiling {g base gain fee : R} (hb : 0 < base)
    (hf : 0 < fee) :
    base * total g base gain fee < (base+gain)*(g*base) := by
  have h := OrderedRing.mul_pos hb hf
  unfold total
  grind

/-- Appending a smaller value lowers the arithmetic average of the powers. Here a is the old sum. -/
theorem appendLower {n a x : R} (h : n*x < a) :
    n*(a+x) < (n+1)*a := by grind

end Unification.Signalling.ReaderReuse
#print axioms Unification.Signalling.ReaderReuse.harmonic
