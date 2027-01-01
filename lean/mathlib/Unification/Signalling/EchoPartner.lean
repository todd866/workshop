import Unification.Signalling.EchoRenew

/-! Reusing one exterior source within a triple of reads. -/
namespace Unification.Signalling.EchoPartner
open Lean.Grind Std EchoRenew
variable {R : Type} [CommRing R]

def shift (p a b c d h : R) := vote (p+4*h) (a-h) (b-h) (c-h) (d-h)

-- Choose the +u shift with weight v and the -v shift with weight u.
-- Total weight u+v. The perturbation of each marginal has mean zero.
theorem partner (p a b c d u v : R) (h : p+a+b+c+d = 1) :
    v*shift p a b c d u + u*shift p a b c d (-v) -
    (u+v)*vote p a b c d =
    (u+v)*u*v*(24-60*p-80*(u-v)) := by
  unfold shift vote squares
  grind

theorem half (p a b c d t : R) (h : p+a+b+c+d = 1) :
    shift p a b c d t + shift p a b c d (-t) -
    2*vote p a b c d = 24*t^2*(2-5*p) := by
  unfold shift vote squares
  grind

end Unification.Signalling.EchoPartner
