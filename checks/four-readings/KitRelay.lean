import Mathlib

/-! Local offsets between two senders and their receivers. -/
namespace KitRelay

structure Site where
  p : Bool
  r : Bool
  c : Bool

def bit (b : Bool) : ℤ := if b then 1 else 0

def q (p r c : Bool) : ℤ := (1 - 2 * bit c) * (bit r - bit p)

def jump (a b : Site) (e : Bool) : ℤ :=
  q (a.p ^^ e) b.r b.c - q b.p b.r b.c

def agrees (a b : Site) (e : Bool) : Prop :=
  (a.c ^^ e) = b.c ∨ (a.p ^^ e) = b.p

theorem queue_range (p r c : Bool) : -1 ≤ q p r c ∧ q p r c ≤ 1 := by
  decide +revert

theorem one_direction (p p' r c : Bool) : q p r c = 1 → q p' r c ≠ -1 := by
  decide +revert

theorem join_test (a b : Site) (e : Bool) :
    jump a b e + jump b a e = 0 ↔ agrees a b e := by
  cases a
  cases b
  unfold agrees
  decide +revert

def twice (f : Bool → ℤ) := f false + f true

end KitRelay
