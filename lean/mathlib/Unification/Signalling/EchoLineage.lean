import Unification.Signalling.EchoEntry

/-! Geometry and selection envelope for first appearance of reader 53. -/
namespace Unification.Signalling.EchoLineage
open EchoEntry

def distance (i : Nat) : Nat :=
  ([1,2,4,8,16,32] : List Nat).countP fun b => (i ^^^ 53) &&& b != 0

theorem founders :
    (∀ b : Bool, fitness 3 9 b = fitness 3 10 b) ∧
    distance 9 = 4 ∧ distance 10 = 6 := by
  constructor
  · intro b
    cases b <;> decide
  · decide

set_option maxHeartbeats 4000000 in
theorem geometry :
    (List.range 64).all (fun i =>
      let d := distance i
      let edits := ([1,2,4,8,16,32] : List Nat).map fun b => distance (i ^^^ b)
      (edits.countP (fun j => j+1 == d) == d) &&
      (edits.count (d+1) == 6-d)) = true := by decide

set_option maxHeartbeats 4000000 in
theorem envelope :
    (List.range 64).all (fun i => [true,false].all fun b =>
      let cap := fitness 3 21 true
      fitness 3 i b ≤ cap && 2499*cap ≤ 2500*fitness 3 i b) = true := by decide

theorem quadratic_monotone (s a b : Int) (h : a ≤ b) (k : b ≤ s) :
    a*(2*s-a) ≤ b*(2*s-b) := by
  have hp := Int.mul_nonneg (show 0 ≤ b-a from by omega)
    (show 0 ≤ 2*s-a-b from by omega)
  grind

end Unification.Signalling.EchoLineage
