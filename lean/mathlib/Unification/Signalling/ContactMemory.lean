import Unification.Signalling.PaidContact

/-! Preserve the next port reading when clearing the old one. -/
namespace Unification.Signalling.ContactMemory
open PaidContact

def differences : Bool × Bool → Bool × Bool :=
  fun (old,fresh) => (old ^^ fresh, fresh)

theorem reversible (p : Bool × Bool) : differences (differences p) = p := by
  rcases p with ⟨a,b⟩
  cases a <;> cases b <;> rfl

/-- The same Boolean update that reconstructs the next port from
the odd slip also recovers the slip when the next port is kept. -/
theorem isolate (old slip : Bool) :
    differences (old,old ^^ slip) = (slip,old ^^ slip) := by
  cases old <;> cases slip <;> rfl

theorem budget (e fee : Rat) :
    0 < net (1-e)-fee ↔ fee < 1-12*e := by
  unfold net
  grind

theorem at_sorting_limit : net (1-1/22) = 5/11 := by
  unfold net
  grind

theorem full_fee (e : Rat) (he : 0 ≤ e) : net (1-e)-1 ≤ 0 := by
  unfold net
  grind

theorem above_limit : net (1-1/16) = 1/4 := by
  unfold net
  grind

end Unification.Signalling.ContactMemory
