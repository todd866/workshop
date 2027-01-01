import Unification.Signalling.EchoPhaseCycle

/-! Sampling corrections in the finite phase game. -/
namespace Unification.Signalling.EchoPhaseHold
open Lean.Grind Std

-- After clearing denominators, these identities compare the expected
-- ratio with the root of the factorial potential from EchoReturnBand.
theorem upper {R : Type} [CommRing R] (t c d : R) :
    t-c-(t-d)*(1+c) = d-(1+t)*c+d*c := by grind

theorem lower {R : Type} [CommRing R] (t c d : R) :
    (1-c)*(t+d)-(t+c) = d-(1+t)*c-d*c := by grind

-- In the lower case the sufficient margin must include d*c.
theorem corrected {R : Type} [CommRing R] (t c d : R) :
    (1-c)*(t+d)-(t+c) = d-(1+t+d)*c := by grind

theorem anchor :
    49*525*10^9 > 48*530*(10^9+7) ∧
    8*10^9*10^6 < 10^16 ∧
    2*200000000000000*8^2 > 54*100^2 ∧ 2^54 > 10^16 := by decide

theorem neutral :
    200000000000000*8^2 > 25*2*251000000*1000^2 ∧
    62*3^25*10^6 < 8^25 ∧
    864665^5 > 14001*32*10^24 ∧
    1135335^5 < 61999*32*10^24 := by decide

end Unification.Signalling.EchoPhaseHold
