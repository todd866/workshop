import Unification.Signalling.TransferSelection

/-! Two end-of-season claims on a common reserve. -/
namespace Unification.Signalling.TransferRation

def fits (c x : Nat) : Nat := if x ≤ c then 1 else 0

-- Skip an unaffordable request without spending anything on it.
def serve (c : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => if x ≤ c then 1 + serve (c-x) xs else serve c xs

theorem pair (c x y : Nat) :
    serve c [x,y] = fits c (min x y) + fits c (x+y) := by
  simp only [serve, fits]
  grind

theorem order (c x y : Nat) : serve c [x,y] = serve c [y,x] := by
  rw [pair,pair,Nat.add_comm x y,Nat.min_comm x y]

theorem saved (b x y : Nat) :
    let s := fits b x + fits b y
    s ≤ serve (2*b) [x,y] ∧ serve (2*b) [x,y] ≤ s+1 := by
  rw [pair]
  simp only [fits]
  grind

theorem rescue (b x y : Nat) :
    fits b x + fits b y < serve (2*b) [x,y] ↔
      (b < min x y ∧ min x y ≤ 2*b) ∨
      (min x y ≤ b ∧ b < max x y ∧ x+y ≤ 2*b) := by
  rw [pair]
  unfold fits
  grind

-- The large claimant can displace both smaller ones.
theorem three (b : Nat) (pos : 0 < b) :
    serve (3*b) [2*b+1,b,b] = 1 ∧ serve (3*b) [b,b,2*b+1] = 2 := by
  simp only [serve]
  grind

-- The affordable prefix suffices whenever all claims up to b go first.
theorem smallFirst (b : Nat) (small rest : List Nat)
    (h : ∀ x ∈ small, x ≤ b) (c : Nat) (fund : small.length*b ≤ c) :
    small.length ≤ serve c (small ++ rest) := by
  induction small generalizing c with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (by simp)
    simp only [List.length_cons,Nat.add_mul,Nat.one_mul] at fund
    have tail := ih (fun y hy => h y (by simp [hy])) (c-x) (by omega)
    simp only [List.cons_append, serve, List.length_cons, ite_eq_left (show x ≤ c by omega)]
    omega

-- Denominator N^2 for two independent draws from N equally likely paths.
theorem atLeastOne (N s : Int) :
    N^2 - (N-s)^2 = 2*s*N - s*s := by grind

end Unification.Signalling.TransferRation
