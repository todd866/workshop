import Unification.Signalling.EchoResolution

/-! Expected squared forecast loss for the symmetric two-mode example. -/
namespace Unification.Signalling.EchoReturn
open Lean.Grind Std
variable {R : Type} [CommRing R]

-- Output is minus the weighted sum of four lags. V = 1 + noise variance.
def loss (V a b c d : R) :=
  1 + V*(a^2+b^2+c^2+d^2) - a*c - b*d - b - d

theorem opposite (x y : R) :
    (1:R)^2*x+(-1:R)^2*y = x+y := by
  rw [EchoResolution.recurrence (1:R) (-1:R) x y]
  grind

-- Two phases share three recent samples but demand different forecasts.
theorem collision (z : R) :
    2*((2-z)^2+(-1-z)^2) = 9+(2*z-1)^2 := by grind

theorem short (V a b : R) :
    4*V*loss V a b 0 0 = 4*V-1 + (2*V*a)^2 + (2*V*b-1)^2 := by
  unfold loss
  grind

theorem long (V a b c d : R) :
    4*(2*V-1)*loss V a b c d =
      4*(2*V-2) + ((2*V-1)*(b+d)-2)^2 +
      ((2*V-1)*(a+c))^2 +
      (2*V-1)*(2*V+1)*((a-c)^2+(b-d)^2) := by
  unfold loss
  grind

theorem literal (v : R) : loss (1+v) 0 1 0 1 = 2*v := by
  unfold loss
  grind

theorem balance {V S L : R} (hs : 4*V*S = 4*V-1)
    (hl : (2*V-1)*L = 2*V-2) (n k f h : R) :
    4*V*(2*V-1)*(n*k*(S-L)-f-n*h) =
      n*k*(2*V+1)-4*V*(2*V-1)*(f+n*h) := by
  have j := congrArg (fun z => (2*V-1)*z) hs
  have l := congrArg (fun z => 4*V*z) hl
  have t : 4*V*(2*V-1)*(S-L) = 2*V+1 := by grind
  have m := congrArg (fun z => n*k*z) t
  grind

end Unification.Signalling.EchoReturn
#print axioms Unification.Signalling.EchoReturn.long
#print axioms Unification.Signalling.EchoReturn.balance
