import Unification.Signalling.EchoCapacity

/-! Stock before use. One unit arrives after each decision and two buy a stream. -/
namespace Unification.Signalling.EchoStores

def nextStock (cap stock used : Nat) := min cap (stock-2*used+1)

def feasible (cap start : Nat) : List Nat → Prop
  | [] => True
  | a :: xs => 2*a ≤ start ∧ feasible cap (nextStock cap start a) xs

def finish (cap start : Nat) : List Nat → Nat
  | [] => start
  | a :: xs => finish cap (nextStock cap start a) xs

theorem ledger (cap start : Nat) (xs : List Nat) (h : feasible cap start xs) :
    finish cap start xs + 2*xs.sum ≤ start+xs.length := by
  induction xs generalizing start with
  | nil => simp [finish]
  | cons a xs ih =>
    simp only [feasible] at h
    have b := ih _ h.2
    simp only [finish, List.sum_cons, List.length_cons]
    unfold nextStock at *
    omega

theorem cyclic (cap start : Nat) (xs : List Nat) (h : feasible cap start xs)
    (endStock : finish cap start xs = start) : 2*xs.sum ≤ xs.length := by
  have := ledger cap start xs h
  omega

theorem cooldown (s : Nat) (a b : Nat) (small : s ≤ 2) (ha : 2*a ≤ s)
    (hb : 2*b ≤ nextStock 2 s a) : a+b ≤ 1 := by
  unfold nextStock at hb
  omega

-- The three coordinates of one closed path starting at (1,1,2).
theorem witness :
    feasible 3 1 [0,1,0,1] ∧ finish 3 1 [0,1,0,1] = 1 ∧
    feasible 3 1 [0,0,1,1] ∧ finish 3 1 [0,0,1,1] = 1 ∧
    feasible 3 2 [0,1,1,0] ∧ finish 3 2 [0,1,1,0] = 2 := by
  simp [feasible, finish, nextStock]

open Lean.Grind Std
variable {R : Type} [CommRing R]

theorem waitGain (x y z d : R) :
    (x+d*z+d^2*z)-(y+d*z+d^2*y) = d^2*(z-y)-(y-x) := by grind

theorem storageGain (x y z : R) :
    (x+3*z)-2*(y+z) = x+z-2*y := by grind

end Unification.Signalling.EchoStores
#print axioms Unification.Signalling.EchoStores.ledger
#print axioms Unification.Signalling.EchoStores.witness
