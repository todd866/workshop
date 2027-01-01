import Unification.Signalling.EchoCommon

/-! A repeated reading can expose triple dependence without revealing the source. -/
namespace Unification.Signalling.EchoRevisit
open Lean.Grind Std
variable {R : Type} [CommRing R]

-- q is the error rate. Multiply probabilities by four for integer coefficients.
-- After disagreement the hidden label is among the reports with mass 2t
-- (unconditional), outside them with mass q-2t.
def hit4 (q t : R) := 2*t*(4-3*q)+(q-2*t)*2*q

theorem factor (q t : R) :
    hit4 q t = 2*q^2 + 2*t*(4-5*q) := by unfold hit4; grind

-- With source retention r, the redraw term is common to both environments.
theorem contrast (q t u r fresh : R) :
    (r*hit4 q t+(1-r)*fresh) - (r*hit4 q u+(1-r)*fresh) =
    2*r*(t-u)*(4-5*q) := by unfold hit4; grind

-- Condition on a training disagreement. Under the two extreme laws,
-- h0 and h1 are probabilities that the revisit matches an offered label.
-- A new disagreement pays 1/3 for an absent guess under law 0
-- and 1/2 for a reported guess under law 1. Equal prior on the laws.
theorem transfer (q r h0 h1 : R)
    (ha : 20*h0 = r*10*q+(1-r)*8)
    (hb : 20*h1 = r*(20-15*q)+(1-r)*8) :
    20*(2*(1-h0)+3*h1-3) = 13*r*(4-5*q)-12 := by
  calc
    _ = 40 - 2*(20*h0) + 3*(20*h1) - 60 := by grind
    _ = _ := by rw [ha, hb]; grind

-- One update contracts the gap to the conditional score by 1-q.
theorem firstEvent (q old fresh : R) :
    ((1-q)*old + q*fresh)-fresh = (1-q)*(old-fresh) := by grind

-- A learner restricted to the same two reports in each independent
-- block sees the same likelihood for every transcript.
theorem transcript {A : Type} (p q : A → R) (same : ∀ a, p a = q a)
    (xs : List A) : (xs.map p).prod = (xs.map q).prod := by
  rw [show p = q from funext same]

end Unification.Signalling.EchoRevisit
