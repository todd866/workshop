import Unification.Signalling.EchoTurnover

/-! Earlier occupied branches dominate later ones at decreasing positive tail values.
Finite rational weights can be scaled to integers. -/
namespace Unification.Signalling.EchoDivision

def total (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n+1 => total f n + f n

def payout (birth value : Nat → Int) (n : Nat) :=
  total (fun j => birth j * value j) n

theorem prefixBound (a b v : Nat → Int) (n : Nat)
    (cap : ∀ j, total a j ≤ total b j)
    (falls : ∀ j, v (j+1) ≤ v j) :
    payout a v n + (total b n - total a n)*v n ≤ payout b v n := by
  induction n with
  | zero => simp [payout, total]
  | succ n ih =>
    have h := Int.mul_nonneg (show 0 ≤ total b (n+1) - total a (n+1) by
      have := cap (n+1); omega) (show 0 ≤ v n - v (n+1) by have := falls n; omega)
    rw [Int.mul_sub] at h
    simp only [payout, total, Int.sub_mul, Int.add_mul] at ih h ⊢
    omega

theorem earlier (a b v : Nat → Int) (n : Nat)
    (cap : ∀ j, total a j ≤ total b j)
    (falls : ∀ j, v (j+1) ≤ v j) (last : 0 ≤ v n) :
    payout a v n ≤ payout b v n := by
  have p := prefixBound a b v n cap falls
  have h := Int.mul_nonneg (show 0 ≤ total b n - total a n by have := cap n; omega) last
  omega

-- An occupied parent must leave at least one occupied child.
theorem daughters (x y : Nat) (h : 0 < x+y) :
    1 ≤ (if x = 0 then 0 else 1) + (if y = 0 then 0 else 1) := by
  split <;> split <;> omega

open Lean.Grind Std
variable {R : Type} [CommRing R]

-- Common-denominator tail of the two geometric contributions.
theorem tailStep (u r x : R) :
    2*(75*x*(2-u)-17*(2-u*r)) -
      u*(75*(x*r)*(2-u)-17*(2-u*r)) =
    (75*x-17)*(2-u)*(2-u*r) := by grind

end Unification.Signalling.EchoDivision
