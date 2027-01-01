import Unification.Signalling.EchoReopen

/-! Two conserved units and a delayed occupancy test. -/
namespace Unification.Signalling.EchoTransit
open Lean.Grind Std EchoReopen

-- A binary readout reversible for each fixed configuration must
-- either pass the direction through or exchange its two labels.
theorem routing (f : Bool → Bool) (h : f true ≠ f false) (x : Bool) :
    f x = (x ^^ f false) := by
  cases x <;> cases a : f false <;> cases b : f true <;> simp_all

-- Each tick has a stay choices and b crossing choices. The first
-- component counts histories ending on the starting side.
def paths (a b : Nat) : Nat → Nat × Nat
  | 0 => (1,0)
  | k+1 =>
    let (r,s) := paths a b k
    (a*r+b*s, b*r+a*s)

theorem total (a b k : Nat) :
    (paths a b k).1 + (paths a b k).2 = (a+b)^k := by
  induction k with
  | zero => simp [paths]
  | succ k ih =>
    rw [Nat.pow_succ, ← ih]
    simp only [paths]
    grind

theorem contrast (a b k : Nat) :
    ((paths a b k).1 : Int) - (paths a b k).2 = ((a:Int)-b)^k := by
  induction k with
  | zero => simp [paths]
  | succ k ih =>
    rw [Int.pow_succ, ← ih]
    simp [paths]
    grind

-- The four possible flag locations have weights r², rs, sr, s².
theorem split (r s : Nat) :
    r*r + r*s + s*r + s*s = (r+s)^2 := by grind

theorem same_site (r s : Nat) (x : Bool) :
    wrong ((r+s)^2) (r*r) x true (!x) < wrong ((r+s)^2) (r*r) x true x ↔
      (r+s)^2 < 2*(r*r) := by
  have h := split r s
  exact flagged _ _ (by omega) x |>.1

theorem adjacent (r s : Nat) (x : Bool) :
    ¬ wrong ((r+s)^2) (r*s) x true (!x) < wrong ((r+s)^2) (r*s) x true x := by
  have h := split r s
  have hs : r*s = s*r := Nat.mul_comm _ _
  have := (flagged ((r+s)^2) (r*s) (by omega) x).1
  omega

theorem gate_window :
    paths 1 7 1 = (1,7) ∧ paths 1 7 2 = (50,14) ∧
    paths 1 7 3 = (148,364) ∧ paths 1 7 4 = (2696,1400) := by decide

-- Equal odds of one or two ticks. The reader reverses the local
-- trace only on a set flag and a report of two ticks. The clock
-- makes e errors per d reports at each delay. Units are 1/(4096*d).
theorem clock_budget (e d cost : Nat) (he : e ≤ d) :
    10*496*e + cost < 10*113*(d-e) ↔ 6090*e + cost < 1130*d := by
  omega

-- A mixture of unlabelled delays uses the same law with averaged t.
theorem no_clock (one two : Nat) :
    512*(one+two) < 16*one+625*two ↔ 496*one < 113*two := by omega

end Unification.Signalling.EchoTransit
