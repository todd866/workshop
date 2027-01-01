import Unification.Signalling.TransferCrossing

/-! Supply by random packing and retention after supply ends. -/
namespace Unification.Signalling.TransferAssembly
open Lean.Grind Std

-- Cancelling the numbers of ordered slots in a random partition into triples.
theorem first (m a b c p : Rat)
    (slot : p*(3*m)*(3*m-1)*(3*m-2) = 6*a*b*c) :
    (m*p)*(3*m-1)*(3*m-2) = 2*a*b*c := by grind

theorem second (m a b c p : Rat)
    (slots : p*(3*m)*(3*m-1)*(3*m-2)*(3*m-3)*(3*m-4)*(3*m-5) =
      36*a*b*c*(a-1)*(b-1)*(c-1)) :
    (m*(m-1)*p)*(3*m-1)*(3*m-2)*(3*m-4)*(3*m-5) =
      4*a*b*c*(a-1)*(b-1)*(c-1) := by grind

-- For indicator I of a positive count, count*I=count and I²=I.
-- Apply to a finite sum of squares with coefficients M₂ and M₁.
theorem cover (prob mean secondMoment : Rat) (pos : 0 < secondMoment)
    (square : 0 ≤ secondMoment^2*prob - 2*secondMoment*mean*mean +
      mean^2*secondMoment) :
    mean^2 ≤ prob*secondMoment := by
  refine Classical.byContradiction fun bad => ?_
  have := Rat.mul_pos pos (show 0 < mean^2-prob*secondMoment by grind)
  grind

-- Three independent errors in the copied switches, separate from loss
-- of a component. Use the contrast of the existing three-switch reader.
theorem contrast :
    let t := EchoHiddenGroups.totals (List.replicate 3 ((1:Rat)-1/20,1/20))
    t.1-t.2 = 729/1000 := by
  have := TransferInheritance.fidelity (1/20)
  dsimp only at *
  grind

theorem joint :
    (1 + (12/1000 : Rat)*(729/1000)) ≤ (1-1/1000)*(1+1/100) := by
  apply (TransferCrossing.retention (1/1000)).mpr
  grind

-- At the upper fixed point of the mean contrast recurrence, independent
-- retention cannot cover the same charge even before taking logarithms.
theorem separate (z : Rat)
    (avg : z ≤ (729/2000)*(1/7+(48/49)*z)) :
    (999/1000)^3*(1+z/7) < 1+(12/1000)*(729/1000) := by
  grind

end Unification.Signalling.TransferAssembly
