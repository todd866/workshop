import Unification.Signalling.EchoContrast

/-! Local carry registers, anonymous pulse counts and a conditional last round. -/
namespace Unification.Signalling.EchoResidual
open EchoContrast

abbrev Stream := List (Fin 3)

def pulses (xs : List Stream) := (xs.map fun x => (run x 0).1).sum
def pending (xs : List Stream) := (xs.map fun x => (run x 0).2).sum
def evidence (xs : List Stream) := (xs.map fun x => (x.map Fin.val).sum).sum

theorem pooling (xs : List Stream) :
    evidence xs = 2*pulses xs + pending xs ∧ pending xs ≤ xs.length := by
  induction xs with
  | nil => simp [evidence, pulses, pending]
  | cons x xs ih =>
    have h := carry x 0 (by decide)
    simp only [evidence, pulses, pending, List.map_cons, List.sum_cons, List.length_cons] at *
    omega

def decidePool (xs : List Stream) (k : Nat) : Bool :=
  if k ≤ 2*pulses xs then true
  else if 2*pulses xs + xs.length < k then false
  else decide (k ≤ 2*pulses xs + pending xs)

theorem exactPool (xs : List Stream) (k : Nat) :
    decidePool xs k = true ↔ k ≤ evidence xs := by
  have h := pooling xs
  unfold decidePool
  split
  · simp; omega
  · split
    · simp; omega
    · simp; omega

-- The other inputs can leave either one or two units needed.
-- Even a decoder told which case holds cannot recover both cuts.
theorem lastBit (f : Fin 3 → Bool) (g : Bool → Bool → Bool) :
    ¬ (∀ x : Fin 3, (g false (f x) = true ↔ 1 ≤ x.val) ∧
                      (g true (f x) = true ↔ 2 ≤ x.val)) := by
  intro all
  have x := all 0
  have y := all 1
  have z := all 2
  simp at x y z
  rcases three f with h | h | h <;> grind

end Unification.Signalling.EchoResidual
#print axioms Unification.Signalling.EchoResidual.exactPool
#print axioms Unification.Signalling.EchoResidual.lastBit
