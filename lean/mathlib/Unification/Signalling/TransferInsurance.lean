import Unification.Signalling.TransferSettlement

namespace Unification.Signalling.TransferInsurance

open Unification.Signalling.TransferSettlement

/-- The event supplies the signed net increment for either search length. -/
structure Event where
  short : Int
  long : Int

def tick (cap price threshold b : Int) (e : Event) : Int :=
  if b < price then b else
    settle cap (b + if b < threshold then e.short else e.long)

def twice (e : Event) : Event := ⟨2 * e.short, 2 * e.long⟩

theorem common_step (cap price threshold b : Int) (e : Event) :
    tick (2*cap) (2*price) (2*threshold) (2*b) (twice e) =
      2 * tick cap price threshold b e := by
  unfold tick settle twice
  have hp : 2*b < 2*price ↔ b < price := by omega
  have ht : 2*b < 2*threshold ↔ b < threshold := by omega
  simp only [hp, ht]
  by_cases p : b < price <;> by_cases t : b < threshold <;> simp [p,t] <;> omega

theorem common_path (cap price threshold b : Int) (es : List Event) :
    (es.map twice).foldl (tick (2*cap) (2*price) (2*threshold)) (2*b) =
      2 * es.foldl (tick cap price threshold) b := by
  induction es generalizing b with
  | nil => rfl
  | cons e es ih =>
    simp only [List.map_cons, List.foldl_cons, common_step, ih]

/-- With nonnegative balances before capacity clipping, opposite sides
of the cap are exactly when pooling saves resources. -/
theorem pooling_gain (cap x y : Int) (hc : 0 ≤ cap) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    settle (2*cap) (x+y) - (settle cap x + settle cap y) =
      min (max 0 (x-cap)) (max 0 (cap-y)) +
      min (max 0 (y-cap)) (max 0 (cap-x)) := by
  unfold settle
  omega

end Unification.Signalling.TransferInsurance
