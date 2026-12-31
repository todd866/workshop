import Unification.Signalling.ResonantInput

/-! A reference and a message use the same oscillator law.
Observation may start at a different tick on each. -/
namespace Unification.Signalling.RelativeInput
open ResonantInput

def mark (s : Modes) : Int := -s.1*s.2.1*s.2.2

def waitTicks (s : Modes) : Nat → Modes
  | 0 => s
  | n+1 => kick (waitTicks s n) 0

theorem stable (s : Modes) (n : Nat) : mark (waitTicks s n) = mark s := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [waitTicks, ← ih]
    simp [mark,kick]
    grind

theorem shift (a b d c : Int) :
    block (0,0,0) b (-a) (-d) c = kick (block (0,0,0) a b d c) 0 := by
  simp [response,kick]
  omega

theorem written (a b d c : Int) :
    mark (block (0,0,0) a b d c) = 16*a*b*d := by
  rw [response]
  simp [mark]
  grind

theorem relation (a b d u v c e : Int) (i j : Nat)
    (ha : a*a=1) (hb : b*b=1) (hd : d*d=1) :
    mark (waitTicks (block (0,0,0) a b d c) i) *
    mark (waitTicks (block (0,0,0) (a*u) b (d*v) e) j) = 256*u*v := by
  rw [stable, stable, written, written]
  grind

/-- Negating both answers produces another phase on the same orbit.
The sign of the unchanged component selects the direction of the turn. -/
theorem ambiguity (p b q c : Int) (h : b=p ∨ b= -p) :
    let old := block (0,0,0) p b q c
    let alt := block (0,0,0) (-p) b (-q) c
    kick old 0 = alt ∨ kick alt 0 = old := by
  simp [response,kick]
  omega

/-- Under a common phase offset the last coordinates retain the second
answer. Together with the invariant product this recovers both. -/
theorem same_tick (s t : Modes) (n : Nat) :
    (waitTicks s n).2.2*(waitTicks t n).2.2 = s.2.2*t.2.2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [waitTicks, waitTicks]
    simp [kick]
    grind

theorem matched (a b d u v c e : Int) (n : Nat) (hd : d*d=1) :
    (waitTicks (block (0,0,0) a b d c) n).2.2 *
    (waitTicks (block (0,0,0) (a*u) b (d*v) e) n).2.2 = 16*v := by
  rw [same_tick,response,response]
  simp
  grind

/-- Pay for a single query channel at the earlier prices.
Here m is the number of incorrect guesses in n equally weighted trials. -/
theorem price (n m : Int) : 30*(n-2*m) > 22*n ↔ 15*m < 2*n := by omega

/-- Consecutive messages share the same phase lag relative to a
reference. Only the half-turn sign of the first message is known. -/
theorem pilot (a b d u v w c e : Int) (n : Nat) (hd : d*d=1) :
    (waitTicks (block (0,0,0) (a*w) b d c) n).2.2 *
    (waitTicks (block (0,0,0) (a*u) b (d*v) e) n).2.2 = 16*v := by
  rw [same_tick,response,response]
  simp
  grind

theorem recover_first (u v : Int) (hv : v*v=1) :
    (256*u*v)*(16*v) = 4096*u := by grind

end Unification.Signalling.RelativeInput
