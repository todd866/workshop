import Unification.Signalling.IndividualEntry

/-! Compare full contributors with noncontributors. In each parity
class, a fraction e of the contributed resources goes to a common
pool. The rest stays among contributors of that class. -/
namespace Unification.Signalling.SharingEntry
open RouteEntry

def share (e p : Rat) := 1-e+e*p
def common (e p : Rat) := e*p

theorem conserved (e p : Rat) :
    p*share e p + (1-p)*common e p = p := by
  unfold share common
  grind

/-- At p=0 compare a rare contributor to the resident. At p=1
compare the resident to a rare noncontributor. The same difference
applies to the two columns at any intermediate p. -/
theorem contrast (base gift own e p : Rat) :
    (base + share e p*gift) - (base + own + common e p*gift) =
    (1-e)*gift - own := by
  unfold share common
  grind

/-- Moving the same fraction of both columns to a different type
changes the entry expression at a fixed resident multiplier. -/
theorem spill (a b c d i j k l e L : Rat) :
    gap (a+e*i) (b+e*j) (c+e*k) (d+e*l) L =
    gap a b c d L + e*(i*(L-d)-l*(a-L)+b*k+c*j) + e^2*(j*k-i*l) := by
  unfold gap
  grind

/-- Independent check on comparing two growth rates. When L is above
both diagonal entries the gap is positive exactly when the squared
discriminant comparison favours growth above L. -/
theorem separator (a b c d L : Rat) :
    (a-d)^2+4*b*c - (2*L-a-d)^2 = 4*gap a b c d L := by
  unfold gap
  grind

/-- A single rational separator certifies opposite two-step responses
to the same reference rate. The bracket is positive at any nonzero
starting composition for positive a,b,L. -/
theorem response (a b c d L x y : Rat) :
    let u := a*x+b*y
    let v := c*x+d*y
    4*(mass b d L (a*u+b*v) (c*u+d*v) - L^2*mass b d L x y) =
      ((a-d)^2+4*b*c - (2*L-a-d)^2)*((a+L)*x+b*y) := by
  rw [separator]
  have h := twice a b c d L x y
  dsimp only at h ⊢
  rw [h]
  grind

#print axioms response
#print axioms conserved
#print axioms contrast
#print axioms spill
end Unification.Signalling.SharingEntry
