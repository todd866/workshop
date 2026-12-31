import Unification.Signalling.PhaseRoles

/-! A satisfied link remains satisfied under single-site strict
improvement. Cut at one such link and read the other links in order. -/
namespace Unification.Signalling.AsyncRoles
open PhaseRoles

def serial (e : Flags) : Flags :=
  let (a,b,c,d) := e
  if a && b then (false,false,c,d) else e

theorem four (a b c d : Bool) (enabled : a && b)
    (odd : xor (xor a b) (xor c d)) :
    count (serial (a,b,c,d)) = 1 := by
  revert a b c d
  decide +kernel

/-- Carry records whether the open run has odd length. -/
def need : Bool → List Bool → Nat
  | b, [] => b.toNat
  | b, false::xs => b.toNat + need false xs
  | b, true::xs => need (!b) xs

def ones : List Bool → Nat
  | [] => 0
  | x::xs => x.toNat + ones xs

inductive Steps : List Bool → List Bool → Prop where
  | done (xs) : Steps xs xs
  | move (pre post ys) :
      Steps (pre ++ false::false::post) ys →
      Steps (pre ++ true::true::post) ys

theorem toggle (xs : List Bool) :
    need true xs ≤ 1+need false xs ∧ need false xs ≤ 1+need true xs := by
  induction xs with
  | nil => decide
  | cons x xs ih => cases x <;> simp [need] <;> omega

theorem lower (b : Bool) (xs : List Bool) : need b xs ≤ b.toNat + ones xs := by
  induction xs generalizing b with
  | nil => simp [need,ones]
  | cons x xs ih =>
    have := ih true
    have := ih false
    cases b <;> cases x <;> simp [need,ones] at * <;> omega

theorem change (pre post : List Bool) (b : Bool) :
    need b (pre ++ true::true::post) ≤ need b (pre ++ false::false::post) := by
  induction pre generalizing b with
  | nil =>
    have := toggle post
    cases b <;> simp [need] <;> omega
  | cons x xs ih =>
    cases x <;> simp [need] <;> apply ih

theorem unavoidable {xs ys : List Bool} (h : Steps xs ys) :
    need false xs ≤ ones ys := by
  induction h with
  | done xs => simpa using lower false xs
  | move pre post ys _ ih => exact Nat.le_trans (change pre post false) ih

theorem prefixStep (a : List Bool) {xs ys : List Bool} (h : Steps xs ys) :
    Steps (a++xs) (a++ys) := by
  induction h with
  | done => exact .done _
  | move pre post ys _ ih =>
    simp only [← List.append_assoc] at *
    exact .move _ _ _ ih

theorem attainable (xs : List Bool) : ∃ ys, Steps xs ys ∧ ones ys = need false xs := by
  match xs with
  | [] => exact ⟨[], .done _, rfl⟩
  | [true] => exact ⟨[true], .done _, rfl⟩
  | false::t =>
    obtain ⟨y,h,e⟩ := attainable t
    exact ⟨false::y, prefixStep [false] h, by simp [ones,need,e]⟩
  | true::false::t =>
    obtain ⟨y,h,e⟩ := attainable t
    exact ⟨true::false::y, prefixStep [true,false] h, by simp [ones,need,e]⟩
  | true::true::t =>
    obtain ⟨y,h,e⟩ := attainable t
    exact ⟨false::false::y, .move [] t _ (prefixStep [false,false] h), by simp [ones,need,e]⟩

theorem trap : need false [true,false,true,false,true] = 3 := by decide

/-- Among odd four-link starts half are already ready. On the rest
two sites race a deadline. t is the probability of delivery before
the deadline conditional on three failures. -/
theorem deadline (d t : Rat) (l : 0 ≤ d) (race : (2+d)*t=2) :
    9/10 < (1+t)/2 ↔ d < 1/2 := by
  have h : 0 < 2+d := by grind
  constructor
  · intro a
    have := Rat.mul_pos h (show 0 < t-4/5 by grind)
    grind
  · intro a
    apply Classical.byContradiction
    intro bad
    have := Rat.mul_nonneg (show 0 ≤ 2+d by grind) (show 0 ≤ 4/5-t by grind)
    grind

#print axioms attainable
#print axioms unavoidable
end Unification.Signalling.AsyncRoles
