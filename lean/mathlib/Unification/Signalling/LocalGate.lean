import Unification.Signalling.RoamingRepair

/-! The idle link is first. A selected site can read whether this
link and the next one hold, then either shift the idle role or stay. -/
namespace Unification.Signalling.LocalGate
open PhaseRoles CycleInheritance CycleExchange LocalRepair

def update (gate : Bool → Bool → Bool) (h : Flags) : Flags :=
  let (a,b,c,d) := h
  if gate a b then (b,c,d,a) else h

theorem closed (g : Bool → Bool → Bool) (off : g false true = false)
    (b c d : Bool) : (update g (false,b,c,d)).1 = false := by
  cases b <;> simp [update, off] <;> split <;> rfl

/-- The very same local observation can occur with one or three bonds. -/
theorem aliasing (g : Bool → Bool → Bool) (on : g false true = true) :
    update g (false,true,false,false) = (true,false,false,false) ∧
    update g (false,true,true,true) = (true,true,true,false) := by
  simp [update,on]

/-- First three attempts succeed, the site is selected, and the
newly enabled fourth attempt succeeds. -/
def witness : Rat := (1/2)^3*(1/4)*(1/2)

theorem surplus (p0 p1 p2 p3 p4 : Rat) :
    2*(0*p0+p1+2*p2+3*p3+4*p4) =
    6*(p3+p4)+2*(p1+2*p2+p4) := by grind

private theorem algebra (x w r C y : Rat)
    (a : C*(x/2) ≤ C*y) (b : (6*r+2*w)*(x/2) ≤ C*(x/2))
    (c : r*(184*x^2 - 12*x) ≤ 1*(184*x^2-12*x))
    (d : 184*x^2 - 12*x < 4*w*x) :
    184*r*x^2 - 4*C*y < 0 := by grind

theorem exclusion (r C : Rat) (l : 0 ≤ r) (u : r ≤ 1)
    (budget : 6*r + 2*witness ≤ C) : score 184 r C < 0 := by
  have bound : z/2 ≤ mixed-r*(1-z) := by
    have := Rat.mul_nonneg (show 0 ≤ 1-r by grind) (show 0 ≤ 1-z by decide +kernel)
    unfold mixed weight
    grind
  have hw : 0 ≤ witness := by decide +kernel
  have h := Rat.mul_le_mul_of_nonneg_left bound
    (show 0 ≤ C by grind)
  have aux := Rat.mul_le_mul_of_nonneg_right budget (show 0 ≤ z/2 by decide +kernel)
  have t : 184*z^2 - 12*z < 4*witness*z := by decide +kernel
  have pos : 0 ≤ 184*z^2 - 12*z := by decide +kernel
  exact algebra z witness r C _ h aux (Rat.mul_le_mul_of_nonneg_right u pos) t

#print axioms closed
#print axioms aliasing
#print axioms exclusion
end Unification.Signalling.LocalGate
