import Unification.Signalling.TransferSpacing

/-! Competition for one unit per tick between three two-read schedules. -/
namespace Unification.Signalling.TransferContest

-- Four times the focal share. b = both correct, i,j = exclusive hits.
theorem split (b i j : Int) :
    4*i + 2*b = 3*(b+i) - (b+j) + (i+j) := by omega

-- With p=x/s and common flip factor removed, these are the three
-- relative returns against population counts e,m,l, n=e+m+l.
def early (s x m l : Int) := 3*s*m + (3*s+x)*l
def middle (s x n e l : Int) := 3*x*n + 3*s*e + (2*s+x)*l
def late (s x e m : Int) := (3*s+x)*e + (2*s+x)*m

def size (s x : Int) := 20*s*s + 12*s*x
def E (s x : Int) := (s-x)*(8*s+6*x)
def M (s x : Int) := 6*s*s + 20*s*x + 6*x*x
def L (s x : Int) := 6*s*(s-x)

theorem interior (s x : Int) (hx : 0 ≤ x) (hs : x < s) :
    0 < E s x ∧ 0 < M s x ∧ 0 < L s x ∧ E s x + M s x + L s x = size s x := by
  unfold E M L size
  have hp : 0 < s := by omega
  have hm := Int.mul_pos (show 0 < 6*s by omega) hp
  have hn := Int.mul_nonneg (show 0 ≤ 20*s by omega) hx
  have ho := Int.mul_nonneg (show 0 ≤ 6*x by omega) hx
  exact ⟨Int.mul_pos (by omega) (by omega), by omega,
    Int.mul_pos (by omega) (by omega), by grind⟩

theorem equalReturns (s x : Int) :
    early s x (M s x) (L s x) = middle s x (size s x) (E s x) (L s x) ∧
    early s x (M s x) (L s x) = late s x (E s x) (M s x) := by
  unfold early middle late size E M L
  constructor <;> grind

-- d=(u,v,w) is the deviation of a challenger from the equilibrium mix.
-- Its relative return against itself, minus the resident return against it.
def gap (s x u v w : Int) :=
  u * early s x (M s x+v) (L s x+w) +
  v * middle s x (size s x) (E s x+u) (L s x+w) +
  w * late s x (E s x+u) (M s x+v)

theorem loss (s x u v w : Int) (h : u+v+w = 0) :
    gap s x u v w = -(4*s*(u*u) + 2*s*(v*v) + 2*(s+x)*(w*w)) := by
  have hw : w = -(u+v) := by omega
  rw [hw]
  unfold gap early middle late size E M L
  grind

private theorem term (a u : Int) (ha : 0 < a) :
    0 ≤ a*(u*u) ∧ (a*(u*u) = 0 → u = 0) := by
  by_cases hu : u = 0
  · simp [hu]
  have hu2 : 0 < u*u := by
    by_cases hp : 0 < u
    · exact Int.mul_pos hp hp
    have := Int.mul_pos (show 0 < -u by omega) (show 0 < -u by omega)
    rw [show u*u = -u * -u by grind]
    exact this
  have := Int.mul_pos ha hu2
  omega

theorem resists (s x u v w : Int) (hx : 0 ≤ x) (hs : x < s)
    (h : u+v+w = 0) (diff : u ≠ 0 ∨ v ≠ 0 ∨ w ≠ 0) :
    gap s x u v w < 0 := by
  rw [loss s x u v w h]
  have := term (4*s) u (by omega)
  have := term (2*s) v (by omega)
  have := term (2*(s+x)) w (by omega)
  omega

theorem majority (s x : Int) :
    size s x < 2*M s x ↔ 2*s*s < 3*x*x + 7*s*x := by
  have eq : 2*M s x - size s x = 4*(3*x*x + 7*s*x - 2*s*s) := by
    unfold size M
    grind
  omega

-- Cleared numerator in the log-distance estimate. Here r is the
-- equilibrium share, y is current, and P = c - a*(y-r).
theorem logNumerator (r y c a P : Int) (pay : P = c - a*(y-r)) :
    r*(P-c)*c - y*(P-c)*P = a*((y-r)*(y-r))*(P-a*r) := by
  rw [pay]
  grind

-- Integer-scaled comparison of returns relative to the early reader.
theorem diagonal (s x u v w : Int) (h : u+v+w = 0) :
    let e := E s x+u
    let m := M s x+v
    let l := L s x+w
    let n := size s x
    middle s x n e l - early s x m l = 4*s*u - 2*s*v ∧
    late s x e m - early s x m l = 4*s*u - 2*(s+x)*w := by
  have hw : w = -(u+v) := by omega
  rw [hw]
  dsimp
  unfold early middle late size E M L
  constructor <;> grind

end Unification.Signalling.TransferContest
