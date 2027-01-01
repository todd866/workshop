import Unification.Signalling.RouteDiversity

/-! Odd and even parents pool separately. Offspring inherit the parental
route policy. Connected offspring keep the offsets and the rest remix. -/
namespace Unification.Signalling.RouteEntry
open CycleInheritance CycleExchange CaptureBond

/-- Columns of offspring weights, written in row-major order. -/
def growth (r o e : Rat) :=
  (o*((1+r)/2), e*((1-(1-z)*r)/2),
   o*((1-r)/2), e*((1+(1-z)*r)/2))

theorem neutral (r p : Rat) :
    let (a,b,_,_) := growth r 1 1
    a*p+b*(1-p) = localStep r p := by
  simp only [growth,localStep]
  grind

/-- Sign of the invasion test at reference multiplier L. -/
def gap (a b c d L : Rat) := (a-L)*(L-d)+b*c

/-- The even column cancels at these reproductive weights. -/
def mass (b d L x y : Rat) := (L-d)*x + b*y

theorem step (a b c d L x y : Rat) :
    mass b d L (a*x+b*y) (c*x+d*y) - L*mass b d L x y =
    gap a b c d L * x := by
  unfold mass gap
  grind

theorem twice (a b c d L x y : Rat) :
    let u := a*x+b*y
    let v := c*x+d*y
    mass b d L (a*u+b*v) (c*u+d*v) - L^2*mass b d L x y =
    gap a b c d L * ((a+L)*x+b*y) := by
  unfold mass gap
  grind

/-- Offspring multipliers are one plus g times net receipts. A and B
are odd retention and even-to-odd transition probabilities. -/
theorem crossover (A B u v w g : Rat) :
    gap (A*(1+g*u)) (B*(1+g*v)) ((1-A)*(1+g*u))
      ((1-B)*(1+g*v)) (1+g*w) =
    g*(B*(u-w)+(1-A)*(v-w) +
      g*((A*u-w)*(w-(1-B)*v)+B*(1-A)*u*v)) := by
  unfold gap
  grind

#print axioms neutral
#print axioms twice
#print axioms crossover
end Unification.Signalling.RouteEntry
