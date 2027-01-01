import Unification.Signalling.TransferContest

/-! Resource carry-over generates read timing without a schedule draw. -/
namespace Unification.Signalling.TransferPrecharge

inductive Time where
  | early | middle | late
  deriving DecidableEq

open Time

-- Proportional precharge c per half-unit, tonic supply b per tick
-- after the first read. Stop at the first crossing.
def next (c b h k : Nat) : Time :=
  if c*k+b ≥ h then early else if c*k+2*b ≥ h then middle else late

theorem window (c b h : Nat)
    (a : 3*c+b < h) (d : 2*c+2*b < h)
    (e : h ≤ 4*c+b) (m : h ≤ 3*c+2*b) (l : h ≤ 2*c+3*b) :
    next c b h 2 = late ∧ next c b h 3 = middle ∧
    (∀ k, 4 ≤ k → next c b h k = early) ∧ h ≤ c*2+3*b := by
  have e2 : c*2 = 2*c := Nat.mul_comm _ _
  have e3 : c*3 = 3*c := Nat.mul_comm _ _
  have e4 : c*4 = 4*c := Nat.mul_comm _ _
  unfold next
  refine ⟨?_, ?_, ?_, by omega⟩
  · split <;> first | omega | (split <;> first | rfl | omega)
  · split <;> first | omega | (split <;> first | rfl | omega)
  · intro k hk
    have := Nat.mul_le_mul_left c hk
    split <;> first | rfl | omega

-- The bits a,b,c indicate sign reversals between consecutive ticks.
def hits (i : Time) (a b c : Bool) : Bool × Bool × Bool :=
  match i with
  | early => (true, !b, b == c)
  | middle => (!a, true, !c)
  | late => (!a, a == b, true)

def takeHalf (own other : Bool) : Nat :=
  if own then (if other then 1 else 2) else 0

def income (i j : Time) (a b c : Bool) : Nat :=
  let u := hits i a b c
  let v := hits j a b c
  1 + takeHalf u.1 v.1 + takeHalf u.2.1 v.2.1 + takeHalf u.2.2 v.2.2

theorem funded (i j : Time) (a b c : Bool) : 2 ≤ income i j a b c := by
  cases i <;> cases j <;> cases a <;> cases b <;> cases c <;> decide

-- Count both members of the pair in the next round.
def count (i j t : Time) (a b c : Bool) : Nat :=
  (if next 1 1 5 (income i j a b c) = t then 1 else 0) +
  (if next 1 1 5 (income j i a b c) = t then 1 else 0)

-- Conditional on k fair redraw opportunities among three transitions,
-- counts are scaled to denominator 48. Group by number of actual flips.
def weights (i j t : Time) : Nat × Nat × Nat × Nat :=
  let g := count i j t
  let a := g false false false
  let b := g true false false + g false true false + g false false true
  let c := g true true false + g true false true + g false true true
  let d := g true true true
  (24*a, 4*(3*a+b), 2*(3*a+2*b+c), 3*(a+b+c+d))

def floor (t : Time) : Nat × Nat × Nat × Nat :=
  match t with
  | early => (48,32,20,12)
  | middle => (0,4,12,15)
  | late => (0,0,4,6)

theorem common (i j t : Time) :
    let w := weights i j t
    let z := floor t
    z.1 ≤ w.1 ∧ z.2.1 ≤ w.2.1 ∧ z.2.2.1 ≤ w.2.2.1 ∧ z.2.2.2 ≤ w.2.2.2 := by
  cases i <;> cases j <;> cases t <;> decide

-- u is redraw weight, v is no-redraw weight.
theorem overlap (u v : Nat) :
    33*(u+v)^3 ≤ 48*v^3 + 36*3*u*v^2 + 36*3*u^2*v + 33*u^3 := by
  have eq : 48*v^3 + 36*3*u*v^2 + 36*3*u^2*v + 33*u^3 =
      33*(u+v)^3 + 15*v^3 + 9*u*v^2 + 9*u^2*v := by grind
  omega

theorem allTimes (u v : Nat) :
    6*u^2*(u+v) ≤ 4*3*u^2*v + 6*u^3 := by
  have eq : 4*3*u^2*v + 6*u^3 = 6*u^2*(u+v) + 6*u^2*v := by grind
  omega

-- With the same two half-units per tick but no rival, two sure hits
-- suffice to reset every reader to early.
theorem privateSupply (i : Time) (a b c : Bool) :
    next 1 1 5 (2*income i i a b c) = early := by
  have := funded i i a b c
  unfold next
  split <;> first | rfl | omega

-- Given coupled single-reader mismatch mass d out of n, independent
-- pairing and common mass at least 33/48 leave at most 5/8 of d.
theorem contraction (n d : Nat) (h : d ≤ n) :
    8 * (15 * (n*n - (n-d)*(n-d))) ≤ 5 * (48*n*d) := by
  have he : n = (n-d)+d := by omega
  have eq : n*n + d*d = (n-d)*(n-d) + 2*n*d := by grind
  have hh : 8*(15*(2*n*d)) = 5*(48*n*d) := by grind
  omega

end Unification.Signalling.TransferPrecharge
