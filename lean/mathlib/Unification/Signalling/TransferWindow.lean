import Unification.Signalling.TransferEscape

/-! Integer certificates for the expanding direction and projected variance. -/
namespace Unification.Signalling.TransferWindow

-- Bound on the left correction from the resolvent inequality.
theorem correction (norm scale : Nat)
    (h : 1000*norm ≤ scale + 669*norm) : 250*norm ≤ scale := by omega

-- On the kernel of the expanding coordinate, |u| ≤ 0.004 ‖y‖.
-- With g ≤ 1 the remaining contraction is at most 0.845.
theorem kernelBound (u y next : Nat) (h : 250*u ≤ y)
    (step : 1000*next ≤ 669*y + 44000*u) :
    1000*next ≤ 845*y := by omega

-- At a positive census displacement the growing eigenvector
-- lies strictly inside the previously verified escape region.
theorem direction (u y : Int) (hu : 0 < u) (hy : y ≤ 44*u) :
    0 < TransferInstability.potential u y :=
  TransferInstability.firstKick u y hu hy

-- Finite geometric sum with ratio b/a, represented after clearing denominators.
def weighted (a b : Int) : Nat → Int
  | 0 => 0
  | n+1 => a * weighted a b n + b^n

theorem varianceSum (a b : Int) (n : Nat) :
    (a-b)*weighted a b n = a^n-b^n := by
  induction n with
  | zero => simp [weighted]
  | succ n ih =>
    rw [weighted, Int.pow_succ, Int.pow_succ]
    calc
      _ = a*((a-b)*weighted a b n) + (a-b)*b^n := by grind
      _ = _ := by rw [ih]; grind

end Unification.Signalling.TransferWindow
