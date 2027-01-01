import Unification.Signalling.EchoRecovery

/-! Paired responses with nonresponse separated from positive ratios. -/
namespace Unification.Signalling.EchoExchange

def down (x y : Nat) : Prop := 0 < y ∧ 21*y < 20*x
def up (x y : Nat) : Prop := 0 < x ∧ 20*x < 19*y

theorem disjoint (x y : Nat) (h : down x y) : ¬down y x := by
  unfold down at *
  omega

theorem reverse (x y : Nat) (h : up x y) : down y x := by
  unfold down
  unfold up at h
  omega

theorem gain (x y g : Nat) (hg : 0 < g) :
    down (g*x) (g*y) ↔ down x y := by
  unfold down
  rw [Nat.mul_left_comm 21 g y, Nat.mul_left_comm 20 g x]
  simp [Nat.mul_lt_mul_left hg, Nat.mul_pos_iff_of_pos_left hg]

-- A downward pair remains downward iff its smaller response clears the floor.
def observed (cut g x : Nat) := if cut ≤ g*x then g*x else 0

theorem censor (cut g x y : Nat) (hg : 0 < g) :
    down (observed cut g x) (observed cut g y) ↔
      down x y ∧ cut ≤ g*y := by
  rw [← gain x y g hg]
  unfold observed down
  split <;> split <;> omega

-- Bound the forward/reverse discrepancy with unknown positive ties and zeros.
theorem gap (total d u tie absent rev : Nat)
    (parts : total = d+u+tie+absent) (rest : rev ≤ u+tie) :
    2*d + absent ≤ total + (d-rev) := by omega

def similar (x y : Nat) : Prop :=
  0 < x ∧ 0 < y ∧ 19*y ≤ 20*x ∧ 20*x ≤ 21*y

theorem tieFloor (cut g x y : Nat) (hg : 0 < g)
    (h : similar (observed cut g x) (observed cut g y)) : similar x y := by
  unfold similar observed at h
  split at h <;> split at h <;> try omega
  rw [Nat.mul_left_comm 19 g y, Nat.mul_left_comm 20 g x,
    Nat.mul_left_comm 21 g y] at h
  simpa [similar, Nat.mul_le_mul_left_iff hg, Nat.mul_pos_iff_of_pos_left hg] using h

-- Sensitivity envelope only, in integer counts.
theorem retention (n kept ties newTies : Nat) (before : 20*ties ≤ n)
    (after : 3*kept ≤ 20*newTies) (noNew : newTies ≤ ties) :
    3*kept ≤ n := by omega

end Unification.Signalling.EchoExchange
#print axioms Unification.Signalling.EchoExchange.tieFloor
