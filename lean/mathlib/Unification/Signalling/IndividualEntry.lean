import Unification.Signalling.RouteEntry

/-! Each parent spends its own capture. The covariance between net
receipts and the inherited offset class changes the entry test. -/
namespace Unification.Signalling.IndividualEntry
open RouteEntry

/-- J is the expectation of expenditure times the connection indicator
given capture. A miss leaves only the maintenance charge K. -/
theorem realised (r z F C J K g : Rat) :
    let kept := r*(1+g*(F-K))-g*J
    let loose := (1-r)*(1+g*(F-K))-g*(C-J)
    let h := (r*C-J)/2
    kept+loose/2 = (1+r)/2*(1+g*(F-C-K)) + g*h ∧
    ((1-z)*loose+z*(1-g*K))/2 =
      (1-(1-z)*r)/2*(1+g*((1-z)*(F-C)-K)) -
      g*(1-z)*(h+z*r*(F-C)/2) := by
  dsimp
  constructor <;> grind

/-- For fixed column sums, the apparent interaction of the two
redistributions cancels. t is the fraction of returns kept individually. -/
theorem correction (A B u v w g t h k : Rat) :
    let a := A*(1+g*u)
    let b := B*(1+g*v)
    let c := (1-A)*(1+g*u)
    let d := (1-B)*(1+g*v)
    gap (a+g*t*h) (b+g*t*k) (c-g*t*h) (d-g*t*k) (1+g*w) =
      gap a b c d (1+g*w) + g^2*t*((w-v)*h+(u-w)*k) := by
  unfold gap
  grind

theorem interpolated (A B u v w g t h k : Rat) :
    gap (A*(1+g*u)+g*t*h) (B*(1+g*v)+g*t*k)
      ((1-A)*(1+g*u)-g*t*h) ((1-B)*(1+g*v)-g*t*k) (1+g*w) =
    g*(B*(u-w)+(1-A)*(v-w) +
      g*((A*u-w)*(w-(1-B)*v)+B*(1-A)*u*v+t*((w-v)*h+(u-w)*k))) := by
  rw [correction, crossover]
  grind

#print axioms realised
#print axioms interpolated
end Unification.Signalling.IndividualEntry
