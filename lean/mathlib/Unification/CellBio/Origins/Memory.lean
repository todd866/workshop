import Unification.CellBio.Origins.Triple

/-! Stationary memory for the two endpoint laws, with equal prior weights.
A gate assigns integer switch weights to four-sign observations. A common
denominator permits randomised gates. All comparisons clear denominators. -/
namespace Unification.CellBio.Origins.Triple

abbrev Gate := Bool → Bool → Bool → Bool → Nat

def mass (x : Nat) (a b c r : Bool) :=
  family x a b c * (if r then 7 else 6) +
  swap (family x) a b c * (if r then 6 else 7)

def rate (g : Gate) (x : Nat) := sum8 fun a b c =>
  mass x a b c true * g a b c true + mass x a b c false * g a b c false

theorem comparable (g : Gate) :
    7 * rate g 0 ≤ 8 * rate g 468 ∧ 7 * rate g 468 ≤ 8 * rate g 0 := by
  simp [rate, sum8, mass, family, swap]
  omega

def mix (u v : Nat) : Law := fun a b c =>
  family 0 a b c * u + family 468 a b c * v

theorem majority (u v : Nat) (h : 49*u ≤ 64*v) (k : 49*v ≤ 64*u) :
    optimal (mix u v) vote := by
  simp [optimal, Bool.forall_bool, mix, family, vote]
  omega

-- In either state the stationary weight is the incoming rate divided
-- by the sum of the two switch rates. Swap the gates for the other state.
theorem stationary (g h : Gate) (f : Reader) :
    let u := rate g 0 * (rate g 468 + rate h 468)
    let v := rate g 468 * (rate g 0 + rate h 0)
    credit (mix u v) f ≤ credit (mix u v) vote := by
  intro u v
  apply dominates _ _ _ (majority u v ?_ ?_)
  · have t := Nat.mul_le_mul (comparable g).1
      (Nat.add_le_add (comparable g).2 (comparable h).2)
    simp only [← Nat.left_distrib] at t
    unfold u v
    simpa only [Nat.mul_mul_mul_comm 7 _ 7, Nat.mul_mul_mul_comm 8 _ 8] using t
  · have t := Nat.mul_le_mul (comparable g).2
      (Nat.add_le_add (comparable g).1 (comparable h).1)
    simp only [← Nat.left_distrib] at t
    unfold u v
    simpa only [Nat.mul_mul_mul_comm 7 _ 7, Nat.mul_mul_mul_comm 8 _ 8] using t

-- A three-state chain moves one step up on 0011, down on 0001,
-- 0010 or 0100, and holds otherwise. Outward steps at either end hold.
def up : Gate := fun a b c r => if !a && !b && c && r then 1 else 0
def down : Gate := fun a b c r =>
  if !a && (( !b && !c && r) || (!b && c && !r) || (b && !c && !r)) then 1 else 0

theorem switches :
    (rate up 0, rate down 0, rate up 468, rate down 468) =
    (3744,10062,3276,11466) := by decide

def total (s t : Nat) := t*t + s*t + s*s

/-- Stationary weights t², st, s² satisfy both adjacent flux equations. -/
theorem balance (s t : Nat) :
    t*t*s = s*t*t ∧ s*t*s = s*s*t := by
  simp only [Nat.mul_comm, Nat.mul_left_comm, and_self]

def top (x y : Nat) :=
  rate up x * rate up x * total (rate up y) (rate down y)

/-- Use majority below the top and odd at the top. The lower two states
cancel in the comparison. Both denominators are positive by switches. -/
theorem strict_gain :
    credit (mix (top 0 468) (top 468 0)) vote <
    credit (mix (top 0 468) (top 468 0)) odd := by decide

#print axioms comparable
#print axioms majority
#print axioms stationary
#print axioms switches
#print axioms balance
#print axioms strict_gain
end Unification.CellBio.Origins.Triple
