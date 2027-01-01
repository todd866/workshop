import Unification.Signalling.ReceiptWindow

/-! Two routes, each blocked with probability b, both blocked with
probability j. Otherwise each slot fails independently with chance x.
The outage state is redrawn per transfer. -/
namespace Unification.Signalling.RouteDiversity
open ReceiptWindow CycleInheritance CycleExchange CaptureBond LocalRepair

def mean (b j : Rat) (f : Rat → Rat → Rat) (x : Rat) :=
  j*f 1 1 + (b-j)*(f 1 x + f x 1) + (1-2*b+j)*f x x

theorem split (b j x : Rat) :
    mean b j (fun u _ => u^4) x - mean b j (fun u v => u^2*v^2) x =
      (b-j)*(1-x^2)^2 ∧
    mean b j (fun u v => u^3*v) x - mean b j (fun u v => u^2*v^2) x =
      (b-j)*x*(1-x)^2 := by
  unfold mean
  constructor <;> grind

/-- First two slots request receipts. The last two are silent. -/
def traffic (q u v : Rat) := bill u q 1 (bill v q 1 2 true) true

theorem orderSaving (b j x q : Rat) :
    mean b j (fun u _ => traffic q u u) x - mean b j (traffic q) x =
      (b-j)*(1-x)^2*(1-q)*(1-2*q) := by
  simp [mean, traffic, bill]
  grind

/-- Maintenance is paid each generation, even without capture. -/
theorem upkeep (F r C p K : Rat) (fixed : localStep r p = p) :
    4*(1-r*mixed)*((F-C)*weight p-F*mixed-K) =
    score F r C - 4*(1-r*mixed)*K := by
  have := stationary F r C p fixed
  grind

/-- Reweight an outcome by its number of failed slots. Summing over
any missing slot pairs an even and an odd count. -/
def tilt (d : Rat) (k : Nat) := if k % 2 = 0 then d else -d

theorem hidden (a b d : Rat) (k : Nat) :
    (a + tilt d k) + (b + tilt d (k+1)) = a+b := by
  unfold tilt
  split <;> split <;> first | omega | grind

#print axioms hidden
#print axioms split
#print axioms orderSaving
#print axioms upkeep
end Unification.Signalling.RouteDiversity
