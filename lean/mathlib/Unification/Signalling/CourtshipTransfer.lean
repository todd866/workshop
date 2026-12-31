import Std

/-! A convention assigns a binary display to each three-cue context.
The chooser pays for success, without pricing any particular display. -/
namespace Unification.Signalling.CourtshipTransfer

abbrev Rule := Bool → Bool → Bool → Bool

def code (b x y z : Bool) : Rule := fun i j k =>
  ((b != (x && i)) != (y && j)) != (z && k)

def infer (f : Rule) : Rule :=
  let b := f false false false
  code b (b != f true false false) (b != f false true false) (b != f false false true)

theorem transfer : ∀ b x y z i j k : Bool,
    infer (code b x y z) i j k = code b x y z i j k := by decide

theorem opposite : ∀ b x y z i j k : Bool,
    code (!b) x y z i j k = !(code b x y z i j k) := by decide

/-- Four demonstrations with the third cue off leave two opposite
continuations on the whole unseen face, for every rule in the family. -/
theorem blind : ∀ b x y z i j : Bool,
    code b x y z i j false = code b x y (!z) i j false ∧
    code b x y z i j true = !(code b x y (!z) i j true) := by decide

/-- On a basis the four observed answers are uniform. The new answer is
the parity of three of them. At counts 0 through 4 the multiplicities of
false and true continuations are (1,0),(1,3),(3,3),(3,1),(0,1). -/
def hits (a b c d e : Bool) : Nat :=
  (if a then 0 else 1) + (if b then 3 else 1) + (if c then 3 else 3) +
  (if d then 1 else 3) + (if e then 1 else 0)

theorem count_bound : (∀ a b c d e : Bool, hits a b c d e ≤ 11) ∧
    hits false true false false true = 11 := by decide

/-- Only novel tests can separate two perfect rehearsers.
N counts novel tests, R repeats. One earns full marks, the other
earns 11/16 on novel tests. V is the reward per success, D a shared
display charge and C the extra cost of processing each test. -/
theorem premium (N R V D C : Nat) :
    V*(16*R+11*N)+D+16*(N+R)*C < V*(16*R+16*N)+D ↔
    16*(N+R)*C < 5*N*V := by
  have a : V*(16*R+16*N) = V*(16*R+11*N)+5*N*V := by grind
  omega

/-- Ordered pairs with replacement. A tester picks the only successful
candidate, breaking ties fairly. Against a score of 11/16 the perfect
type wins a mixed pair in 21/32 cases. Homogeneous pairs cancel.
H and L count the two types, W values the better match, K pays for testing. -/
theorem chooser (H L W K : Nat) :
    W*(32*H*H + 16*(H*L+L*H)) + 32*(H+L)*(H+L)*K <
    W*(32*H*H + 21*(H*L+L*H)) ↔
    16*(H+L)*(H+L)*K < 5*H*L*W := by
  have e : W*(32*H*H + 21*(H*L+L*H)) =
      W*(32*H*H + 16*(H*L+L*H)) + 2*(5*H*L*W) := by grind
  have f : 32*(H+L)*(H+L)*K = 2*(16*(H+L)*(H+L)*K) := by grind
  omega

/-- No population composition makes testing profitable at this price. -/
theorem ceiling (H L W K : Nat) (price : 5*W ≤ 64*K) :
    5*H*L*W ≤ 16*(H+L)*(H+L)*K := by
  have spread : 4*H*L ≤ (H+L)*(H+L) := by
    rcases Nat.le_total H L with h|h
    · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
      have e : (H+(H+d))*(H+(H+d)) = 4*H*(H+d)+d*d := by grind
      omega
    · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
      have e : (L+d+L)*(L+d+L) = 4*(L+d)*L+d*d := by grind
      omega
  calc
    _ = H*L*(5*W) := by grind
    _ ≤ H*L*(64*K) := Nat.mul_le_mul_left _ price
    _ = 16*(4*H*L)*K := by grind
    _ ≤ 16*((H+L)*(H+L))*K := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ spread)
    _ = _ := by grind

theorem balanced (W K : Nat) : 16*(1+1)*(1+1)*K < 5*1*1*W ↔ 64*K < 5*W := by
  simp

#print axioms transfer
#print axioms opposite
#print axioms blind
#print axioms count_bound
#print axioms premium
#print axioms chooser
#print axioms ceiling
#print axioms balanced
end Unification.Signalling.CourtshipTransfer
