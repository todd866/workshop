import Unification.Signalling.LocalGate

/-! A single permission to attempt repairs passes to the next contact.
Only a newly formed bond decrements its remaining quota. -/
namespace Unification.Signalling.RepairToken
open AsyncRoles

def remaining : Nat → List Bool → Nat
  | 0, _ => 0
  | n+1, [] => n+1
  | n+1, true::xs => remaining n xs
  | n+1, false::xs => remaining (n+1) xs

theorem balance (xs : List Bool) (n : Nat) :
    remaining n xs = n - ones xs := by
  induction xs generalizing n with
  | nil => cases n <;> simp [remaining,ones]
  | cons b xs ih =>
    cases n <;> cases b <;> simp [remaining,ones,ih] <;> omega

theorem halt (xs : List Bool) : remaining 3 xs = 0 ↔ 3 ≤ ones xs := by
  rw [balance]
  omega

/-- A monitor reading only the success stream must distinguish every
live prefix count. Feed the same suffix of successes to two states. -/
theorem distinct {S : Type} (state : Nat → S) (next : S → S) (done : S → Prop)
    (step : ∀ i, state (i+1) = next (state i))
    (exactStop : ∀ i, done (state i) ↔ 3 ≤ i)
    (i j : Nat) (lt : i < j) (live : j < 3) : state i ≠ state j := by
  intro eq
  have same (k : Nat) : state (i+k) = state (j+k) := by
    induction k with
    | zero => exact eq
    | succ k ih => rw [Nat.add_succ, Nat.add_succ, step (i+k), step (j+k), ih]
  have h := (exactStop (j+(3-j))).2 (by omega)
  rw [← same (3-j)] at h
  have := (exactStop _).1 h
  omega

open CycleInheritance CycleExchange LocalRepair

private theorem lossAlgebra (r C y x : Rat) (l : 0 ≤ r)
    (c : 6*r ≤ C) (d : 184*x^2 ≤ 24*y) (u : 0 ≤ y) :
    184*r*x^2 - 4*C*y ≤ 0 := by
  have := Rat.mul_le_mul_of_nonneg_left d l
  have := Rat.mul_le_mul_of_nonneg_right c u
  grind

/-- A lost token ends the episode before connection. Each attempt
requires at least one hop, so extending the deadline cannot rescue
this loss rate at packet value 184, even with no fee for transmission. -/
theorem lossLimit (r C H : Rat) (l : 0 ≤ r) (budget : 6*r ≤ C)
    (traffic : C ≤ H) (loss : r + H/100000 ≤ 1) :
    score 184 r C ≤ 0 := by
  have ur : r ≤ 100000/100006 := by grind
  have le := Rat.mul_le_mul_of_nonneg_right ur (show 0 ≤ 1-z by decide +kernel)
  have d : 184*z^2 ≤ 24*(mixed-(100000/100006)*(1-z)) := by decide +kernel
  have pos : 0 ≤ mixed-(100000/100006)*(1-z) := by decide +kernel
  exact lossAlgebra r C (mixed-r*(1-z)) z l budget (by grind) (by grind)

#print axioms lossLimit
#print axioms halt
#print axioms distinct
end Unification.Signalling.RepairToken
