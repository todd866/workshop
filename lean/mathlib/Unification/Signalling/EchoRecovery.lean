import Unification.Signalling.EchoSupply

/-! Separating the start of a response from its completion. -/
namespace Unification.Signalling.EchoRecovery
open Lean.Grind Std DefensiveEcho EchoRegeneration
variable {R : Type} [CommRing R]

-- q is the probability of no event in a whole half-cycle.
theorem early (q : R) :
    (1-q^2)^2 - 2*(1-q)^2 = (1-q)^2*((1+q)^2-2) := by grind

-- v and w are probabilities of one and at least two events respectively.
theorem combine (q v w : R) (total : q+v+w = 1) :
    1-q^2-2*q*v = (1+q)*w+v*(v+w) := by grind

theorem late (q v w : R) (total : q+v+w = 1) :
    (1-q^2)*(1-q^2-2*q*v)-2*(1-q)*w =
    (1-q)*(w*((1+q)^2-2)+(1+q)*v*(v+w)) := by
  rw [combine q v w total]
  grind

-- Comparing the second shock after two different recovery histories.
theorem orderGap (r lo hi f g : R) :
    (2-g)*advance r hi - (2-f)*advance r lo =
    (2-g)*(advance r hi-advance r lo)+(f-g)*advance r lo := by grind

theorem renewed (c a m : R) (hc : 10*c = 9) (ha : 2*a = 1) :
    1000*(step c a m-m) = m*(27*m-20)*(25-27*m) := by
  have := roots (m := m) (a := a) hc
  grind

end Unification.Signalling.EchoRecovery
#print axioms Unification.Signalling.EchoRecovery.late
