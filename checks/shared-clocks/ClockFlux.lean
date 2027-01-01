import Mathlib

namespace ClockFlux
-- Coordinates are relative to the last route. The other store may be full.
abbrev View := Bool × Bool × Bool

def view (other drainLast drainOther repeatRoute : Bool) : View :=
  let a := !drainLast
  let b := other && !drainOther
  (if repeatRoute then b else a, drainLast || (other && drainOther),
    !(if repeatRoute then a else b))

def trip (v : View) := !(v.1 || v.2.1 || v.2.2)

theorem identify (o a b r : Bool) :
    trip (view o a b r) = (!o && !a && r) := by decide +revert

theorem safe (o a b : Bool) : trip (view o a b false) = false := by
  rw [identify]; simp

theorem startup : trip (false,false,true) = false := by rfl

-- For each nonalarm view there is an alternating witness or the initial fill.
theorem cover : ∀ o a b r : Bool, trip (view o a b r) = false →
    view o a b r = (false,false,true) ∨
    ∃ x y z : Bool, view o a b r = view x y z false := by decide

theorem maximal (f : View → Bool) (initial : f (false,false,true) = false)
    (good : ∀ x y z : Bool, f (view x y z false) = false)
    (o a b r : Bool) (yes : f (view o a b r) = true) :
    trip (view o a b r) = true := by
  cases h : trip (view o a b r) with
  | true => rfl
  | false =>
    rcases cover o a b r h with he | ⟨x,y,z,he⟩
    · rw [he, initial] at yes; contradiction
    · rw [he, good] at yes; contradiction

-- The divert gate swaps the work port with a repair line.
def route (v : View) (p : Bool × Bool) := if trip v then (p.2,p.1) else p
theorem undo (v : View) (p : Bool × Bool) : route v (route v p) = p := by
  unfold route; split <;> simp

theorem waitEquations (d : ℚ) (lo : 0 < d) (hi : d < 1) :
    let S := 2/(1-d)+1/d
    let D := 2/(1-d)+2/d
    S = 1+d*S+(1-d)*D/2 ∧ D = 1+d*S+(1-d)*D := by
  have h : 1-d ≠ 0 := by linarith
  dsimp
  constructor <;> field_simp <;> ring

theorem minimumWait (d : ℚ) (lo : 0 < d) (hi : d < 1) :
    8 ≤ 2/(1-d)+2/d := by
  have h : 0 < 1-d := by linarith
  field_simp
  nlinarith [sq_nonneg (2*d-1)]

end ClockFlux

namespace ClockFlux

theorem vetoes :
    view true false false false = (true,false,false) ∧
    view true true false false = (false,true,false) ∧
    trip (false,false,true) = false := by decide

theorem margin (N : ℚ) (h : 3600 ≤ N) :
    let repair := 3/4*(N-72)-10
    let falseAlarm := 2/3*N+172
    let silent := (2/3+1/36)*N+2
    N*(1/12:ℚ) - 236 ≤ repair - falseAlarm ∧
    64 ≤ repair - falseAlarm ∧ 64 ≤ repair - silent := by
  dsimp
  constructor
  · linarith
  · constructor <;> linarith

end ClockFlux
