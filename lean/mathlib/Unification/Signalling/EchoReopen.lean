import Unification.Signalling.EchoLinks

/-! A change invisible in every pair can change the best return action. -/
namespace Unification.Signalling.EchoReopen

-- Divide by 8q for the probability of a particular (hit, trace, flag).
-- m/(4q) is the probability of an erroneous trace and a set flag.
def mass (q m : Nat) (hit trace flag : Bool) : Nat :=
  if hit == trace then (if flag then q-m else 2*q+m)
  else if flag then m else q-m

theorem pairs (q m : Nat) (ok : m ≤ q) (a b : Bool) :
    mass q m a b false + mass q m a b true = (if a == b then 3*q else q) ∧
    mass q m a false b + mass q m a true b = (if b then q else 3*q) ∧
    mass q m false a b + mass q m true a b = (if b then q else 3*q) := by
  cases a <;> cases b <;> simp [mass] <;> omega

-- The action is whether to change route. It should equal the first hit.
def wrong (q m : Nat) (trace flag action : Bool) :=
  mass q m (!action) trace flag

theorem unflagged (q m : Nat) (ok : m ≤ q) (pos : 0 < q) (x : Bool) :
    wrong q m x false x < wrong q m x false (!x) := by
  cases x <;> simp [wrong, mass] <;> omega

theorem flagged (q m : Nat) (ok : m ≤ q) (x : Bool) :
    (wrong q m x true (!x) < wrong q m x true x ↔ q < 2*m) ∧
    (wrong q m x true (!x) = wrong q m x true x ↔ q = 2*m) := by
  cases x <;> simp [wrong, mass] <;> omega

-- At the tie the return cost cannot distinguish the two gate states.
theorem neutral (q m : Nat) (tie : q = 2*m) (x f localBit extraBit : Bool) :
    wrong q m x f (if f then extraBit else localBit) = wrong q m x f localBit := by
  cases x <;> cases f <;> cases localBit <;> cases extraBit <;>
    simp [wrong, mass] <;> omega

-- A strictly positive pulled-back test remains positive after mixing
-- any nonempty collection of founders with natural multiplicities.
theorem founders {I : Type} (v : I → Int) (good : ∀ i, 0 < v i)
    (i : I) (xs : List I) : 0 < ((i :: xs).map v).sum := by
  induction xs generalizing i with
  | nil => simpa using good i
  | cons j xs ih =>
    rw [List.map_cons, List.sum_cons]
    exact Int.add_pos (good i) (ih j)

end Unification.Signalling.EchoReopen
