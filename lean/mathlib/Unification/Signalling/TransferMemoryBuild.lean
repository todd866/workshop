import Unification.Signalling.TransferMemoryCarry

namespace Unification.Signalling.TransferMemoryBuild

/-- Total expected service through n rounds, in common integer units. -/
def total (service : Nat → Int) : Nat → Int
  | 0 => 0
  | n+1 => total service n + service n

/-- Summing the one-round inequalities retains both boundary terms.
The finite-state check supplies these inequalities before averaging. -/
theorem bound (service potential : Nat → Int) (rate : Int)
    (step : ∀ i, service i + potential (i+1) ≤ rate + potential i)
    (n : Nat) :
    total service n + potential n ≤ (n : Int)*rate + potential 0 := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    have := step n
    rw [total, Int.natCast_succ, Int.add_mul, Int.one_mul]
    omega

theorem attained (service potential : Nat → Int) (rate : Int)
    (step : ∀ i, service i + potential (i+1) = rate + potential i)
    (n : Nat) :
    total service n + potential n = (n : Int)*rate + potential 0 := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    have := step n
    rw [total, Int.natCast_succ, Int.add_mul, Int.one_mul]
    omega

/-- Positive service preserves the earlier ordering of vote rules. -/
theorem fundedReader (gain count : Int) (hg : 0 < gain) (hc : 0 < count)
    (strict tie : Bool) :
    (0 < count * ((if tie then gain else 0) - (if strict then gain else 0))) ↔
      strict = false ∧ tie = true := by
  rw [← TransferMemoryCarry.policy gain hg strict tie]
  constructor
  · intro h
    apply Classical.byContradiction
    intro hn
    exact (Int.not_lt.mpr (Int.mul_nonpos_of_nonneg_of_nonpos
      (Int.le_of_lt hc) (Int.not_lt.mp hn))) h
  · exact Int.mul_pos hc

/-- A first payment above capacity leaves no way to start from off. -/
theorem cannotStart (b cap build run : Int) (hb : b ≤ cap)
    (h : cap < build + run) : b - build - run < 0 := by omega

end Unification.Signalling.TransferMemoryBuild
