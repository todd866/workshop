import Unification.Signalling.EchoTimer

/-! A uniformly random bit can contribute through a fourth-order distinction. -/
namespace Unification.Signalling.EchoRelative

-- Conditional weight of arriving at position 00, out of 4096.
-- d is the number of occupied far sides, from zero to two.
def arrive (stay : Nat) (d : Fin 3) : Nat :=
  stay^(2-d.val) * (64-stay)^d.val

-- For a specified final phase and a set flag, a is the reversing
-- distance for the two-tick start and b for the one-tick start.
def errors (a b : Fin 3) := arrive 50 a + arrive 8 b

theorem static : ∀ a : Fin 3, errors a a < 4096 := by decide

theorem unique : ∀ a b : Fin 3,
    4096 < errors a b ↔ a = 0 ∧ b = 2 := by decide

-- At every phase, 8192 histories reverse the trace across both
-- flag values. With no flag the total mass is 24576.
theorem unflagged (a b : Fin 3) : 2*(8192-errors a b) < 24576 := by
  omega

-- The two phases exchange the one-tick contribution. Forgetting
-- the phase removes the distinction between the two dynamics.
theorem erase_phase (a b : Fin 3) :
    errors a b + errors b a = errors a a + errors b b := by
  unfold errors
  omega

-- For the same flag and phase, start from the number of local
-- errors. Summing over either direction or trace gives the total.
def entry (n e : Nat) (h x : Bool) := if h == x then n-e else e

theorem erase_bit (n e : Nat) (ok : e ≤ n) (x : Bool) :
    entry n e false x + entry n e true x = n ∧
    entry n e x false + entry n e x true = n := by
  cases x <;> simp [entry] <;> omega

theorem saving :
    10*(2*errors 0 2-8192)*4096 = 1925*65536 ∧
    1925-1024 = (901 : Nat) := by decide

end Unification.Signalling.EchoRelative
