import Unification.Signalling.BondBudget

/-! Each active edge stops on its own first success. There is no
message between edges during repair. -/
namespace Unification.Signalling.LocalRepair
open CycleInheritance CycleExchange CaptureBond BondBudget

theorem single (n : Nat) : cost (retry n 1) = 2*reach (retry n 1) 1 := by
  induction n with
  | zero => decide +kernel
  | succ k ih =>
    have done : retry k 0 = .stop := by cases k <;> rfl
    rw [retry, done, cost, reach, ih]
    simp [cost, reach]
    grind

def score (F r C : Rat) := F*r*z^2 - 4*C*(mixed-r*(1-z))

theorem stationary (F r C p : Rat) (fixed : localStep r p = p) :
    4*(1-r*mixed)*((F-C)*weight p-F*mixed) = score F r C := by
  have a : (1-r*mixed)*weight p = mixed-r*(1-z) := by
    unfold localStep at fixed
    unfold mixed weight
    grind
  have sq : mixed*mixed = 1-z+z^2/4 := by decide +kernel
  unfold score
  grind

def penalty (s : Rat) :=
  16*z-244*z^2-244*z^2*(1-s) +
  (1-s)^2*(32*(1-z)*(1+2*s+3*s^2)+244*z^2*(2+3*s))

theorem reduction (s : Rat) :
    score 244 (hold s) (8*s) = -s*penalty s := by
  unfold score hold penalty mixed weight
  grind

private theorem quadratic (x b : Rat) (h : 0 ≤ x) (k : 30 ≤ b)
    (strong : x ≤ 1/4 → 80 ≤ b) :
    0 ≤ 16*z-244*z^2-244*z^2*x+x^2*b := by
  have a : 1/250 ≤ 16*z-244*z^2 := by decide +kernel
  have c := Rat.mul_le_mul_of_nonneg_left (show 244*z^2 ≤ 11/10 by decide +kernel) h
  have sq := Rat.mul_nonneg h h
  by_cases low : x ≤ 1/4
  · have := Rat.mul_le_mul_of_nonneg_left (strong low) sq
    have sq2 : 0 ≤ (1600*x-11)*(1600*x-11) := by
      rcases show 0 ≤ 1600*x-11 ∨ 0 ≤ 11-1600*x by grind with l|l
      · exact Rat.mul_nonneg l l
      · have := Rat.mul_nonneg l l
        grind
    grind
  · have := Rat.mul_le_mul_of_nonneg_left k sq
    have := Rat.mul_nonneg h (show 0 ≤ x-1/4 by grind)
    grind

theorem identical (s : Rat) (l : 0 ≤ s) (u : s ≤ 1) :
    score 244 (hold s) (8*s) ≤ 0 := by
  have pos : 0 ≤ penalty s := by
    unfold penalty
    have := Rat.mul_nonneg l l
    apply quadratic
    · grind
    · unfold z; grind
    · intro h
      have := Rat.mul_nonneg (show 0 ≤ s-3/4 by grind) (show 0 ≤ s-3/4 by grind)
      unfold z
      grind
  rw [reduction]
  have := Rat.mul_nonneg l pos
  grind

theorem path :
    let s := reach (retry 16 1) 1
    0 < score 184 (connected s s s 0) (3*cost (retry 16 1)) := by decide +kernel

theorem ring :
    let s := reach (retry 9 1) 1
    0 < score 245 (hold s) (4*cost (retry 9 1)) := by decide +kernel

/-- Choose one idle edge uniformly or let every edge independently
sit out with probability one quarter. The same marginal budget
does not guarantee the same chance of connecting the group. -/
theorem matched (s : Rat) : 4*(2*(3*s/4)) = 3*(2*s) ∧
    connected s s s 0 - hold (3*s/4) = s^3*(243*s-176)/256 := by
  unfold connected hold
  grind

theorem fee :
    let s := reach (retry 16 1) 1
    0 < score 200 (connected s s s 0) (3*cost (retry 16 1)+1/2) ∧
    score 184 (connected s s s 0) (3*cost (retry 16 1)+1/1000) < 0 := by
  decide +kernel

#print axioms identical
#print axioms matched
end Unification.Signalling.LocalRepair
