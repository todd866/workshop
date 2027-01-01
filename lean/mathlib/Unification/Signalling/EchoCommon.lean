import Unification.Signalling.EchoWarning

/-! Three phase readings with equal pair distributions and different alarm meaning. -/
namespace Unification.Signalling.EchoCommon
open Lean.Grind Std

-- For a fixed triple of labels assign mass a to all equal, b to each
-- specified two-equal triple and c to each specified all-distinct triple.
-- The mass at each fixed equal pair is a+4b, and at each unequal pair 2b+3c.
variable {R : Type} [CommRing R]

theorem equalPair (a b t : R) :
    (a-12*t)+4*(b+3*t) = a+4*b := by grind

theorem distinctPair (b c t : R) :
    2*(b+3*t)+3*(c-2*t) = 2*b+3*c := by grind

-- Given one original phase, the phase and tag source each change
-- with probability q. Each of the three two-equal classes has mass t.
theorem mismatch (q t : R) : t+t+(q-2*t) = q := by grind

theorem missed (q d t : R) :
    t + (q-t)*(1-d) = q*(1-d)+d*t := by grind

-- Reduce the three actions to the earlier swap-and-detect kernel.
-- w is alarm probability, z is the probability of alarm or silent change.
theorem reduction (w z f d keep other restart : R)
    (hf : 4*f = 5*z) (hd : d*z = w) :
    5*(1-f)*keep + f*((1-d)*(keep+4*other)+d*(keep+4*restart)) =
    5*((1-z)*keep+(z-w)*other+w*restart) := by
  grind

-- On disagreement a named phase has weight b and an absent phase has
-- weight c. If t is total mass of one two-equal class then 20b = t.
theorem decoding (q t b c : R) (hb : 20*b = t) (hc : 60*c = q-2*t) :
    60*(b-c) = 5*t-q := by grind

end Unification.Signalling.EchoCommon
