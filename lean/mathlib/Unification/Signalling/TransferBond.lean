import Unification.Signalling.TransferYield

/-! Pair retention from a local surplus and the cost of rematching the rest. -/
namespace Unification.Signalling.TransferBond
open TransferPrecharge Time

def keep (i j : Time) (a b c : Bool) : Bool :=
  decide (4 < max (income i j a b c) (income j i a b c))

theorem complementary (i j : Time) (a b c : Bool) :
    keep i j a b c = true →
    count i j early a b c = 1 ∧ count i j middle a b c + count i j late a b c = 1 := by
  cases i <;> cases j <;> cases a <;> cases b <;> cases c <;> decide

theorem bothPaid (i j : Time) (a b c : Bool) :
    4 ≤ min (income i j a b c) (income j i a b c) →
    count i j early a b c = 2 := by
  cases i <;> cases j <;> cases a <;> cases b <;> cases c <;> decide

-- Unnormalised counts from unretained pairs. With k potential redraws,
-- sum over their locations and fair outcomes. A path with r actual flips
-- occurs choose(3-r,k-r) times.
def loose (i j t : Time) (a b c : Bool) :=
  if keep i j a b c then 0 else count i j t a b c

def pool (i j t : Time) (k : Fin 4) : Nat :=
  let g := loose i j t
  let z := g false false false
  let a := g true false false + g false true false + g false false true
  let b := g true true false + g true false true + g false true true
  match k.val with
  | 0 => z
  | 1 => 3*z+a
  | 2 => 3*z+2*a+b
  | _ => z+a+b+g true true true

theorem balance (i j : Time) (k : Fin 4) :
    pool i j middle k ≤ 2*pool i j early k ∧ pool i j late k ≤ pool i j early k := by
  have h : ∀ t : Fin 4, t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by
    intro t
    omega
  rcases h k with rfl|rfl|rfl|rfl <;> cases i <;> cases j <;> decide

-- s scales weights (2,1,1+p) with p=x/s. Each retained early
-- reader has one middle or late partner, in counts a and b.
def cost (s x e m l : Nat) := 2*s*e*e + s*m*m + (s+x)*l*l

theorem looseBound (s x e m l : Nat) (hx : x ≤ s) (hm : m ≤ 2*e) (hl : l ≤ e) :
    cost s x e m l ≤ 2*s*e*(e+m+l) := by
  have h1 := Nat.mul_le_mul_left (s*m) hm
  have h2 := Nat.mul_le_mul_left ((s+x)*l) hl
  have h3 := Nat.mul_le_mul_right (l*e) (show s+x ≤ 2*s by omega)
  have eq : 2*s*e*(e+m+l) = 2*s*e*e + s*m*(2*e) + 2*s*(l*e) := by grind
  have eq' : (s+x)*l*e = (s+x)*(l*e) := by grind
  unfold cost
  omega

theorem premium (s x e m l a b : Nat) (hx : x ≤ s) (hm : m ≤ 2*e) (hl : l ≤ e) :
    let u := e+m+l
    let k := a+b
    (u+2*k)*cost s x e m l + u*(2*s*k*k) ≤ u*cost s x (e+k) (m+a) (l+b) := by
  intro u k
  have hh := Nat.mul_le_mul_left (2*k) (looseBound s x e m l hx hm hl)
  have eq : u*cost s x (e+k) (m+a) (l+b) =
      u*cost s x e m l + (2*k)*(2*s*e*(e+m+l)) + u*(2*s*k*k) +
      u*(s*a*(2*m+a)+(s+x)*b*(2*l+b)) := by
    unfold cost
    dsimp [u]
    grind
  rw [Nat.add_mul, eq]
  omega

-- Paying one half-unit from surplus preserves the early crossing.
theorem payer (k : Nat) (h : 4 < k) : next 1 1 5 (k-1) = early := by
  unfold next
  split <;> first | rfl | omega

-- Coordinate variance decomposition for two pools, retained and loose.
theorem variance (r u a z : Int) :
    (r+u)*(r*a*a + u*z*z) - (r*a+u*z)^2 = r*u*((a-z)*(a-z)) := by
  grind

-- Among retained endpoints, half are early, a are middle and b late
-- in counts with early count a+b. The maximal weighted diagonal has
-- all non-early readers late.
theorem ceiling (s x a b : Nat) :
    cost s x (a+b) a b ≤ (3*s+x)*(a+b)*(a+b) := by
  have eq : (3*s+x)*(a+b)*(a+b) =
      cost s x (a+b) a b + x*a*a + 2*(s+x)*a*b := by
    unfold cost
    grind
  omega

theorem costLimit (s x : Nat) (h : x ≤ s) :
    (s-x)*(3*s+x) ≤ 3*s*s := by
  have he : s = (s-x)+x := by omega
  have eq : 3*s*s = (s-x)*(3*s+x) + 2*s*x + x*x := by grind
  omega

end Unification.Signalling.TransferBond
