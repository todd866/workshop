import Unification.Signalling.EchoDrive

/-! Work scheduling for the common drive. L is squared bit polarisation. -/
namespace Unification.Signalling.EchoWork
open Lean.Grind Std EchoDrive
variable {R : Type} [CommRing R]

def scaled (b l : R) := 2*l+(15+3*l)*b

theorem link {u v b d c l : R} (hu : 5*u = 1+4*b) (hv : 5*v = 1+4*d)
    (hc : 2*c = 1+l) (hs : 10*v = ten u c) :
    40*d = 2*scaled b l := by
  rw [update hu hv hc hs]
  unfold scaled
  grind

theorem propagate (a b l : R) :
    scaled a l - scaled b l = (15+3*l)*(a-b) := by
  unfold scaled
  grind

theorem order (b x y : R) :
    (40*y+(15+3*y)*scaled b x) - (40*x+(15+3*x)*scaled b y) = 10*(y-x) := by
  unfold scaled
  grind

theorem ceiling (b l : R) :
    20-scaled b l = (15+3*l)*(1-b)+5*(1-l) := by
  unfold scaled
  grind

theorem force (b x y : R) :
    scaled b y - scaled b x = (2+3*b)*(y-x) := by
  unfold scaled
  grind

end Unification.Signalling.EchoWork
#print axioms Unification.Signalling.EchoWork.order
