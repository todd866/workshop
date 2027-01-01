import Unification.Signalling.EchoRelocation

/-! Independent uniform routing to gates. Compare matching the chance
of opening with matching marginal passage. -/
namespace Unification.Signalling.EchoGates
open EchoRelocation

-- For k gates a shared choice occurs with probability 1/k.
theorem wide (k : Int) :
    0 < score 1 (256*k) (80*k) (25*k+55*1) ↔ k ≤ 4 := by
  rw [common_coin]
  omega

-- Each gate admits at most one unit. A collision awards a fair chance
-- to each. Keeping the opening bias fixed also changes throughput.
theorem narrow_fixed (k : Int) :
    0 < score 1 (512*k) (160*k-80) (50*k-50) ↔ k ≤ 44 := by
  rw [threshold]
  omega

-- The chance of passing a narrow gate given it opens is
-- (2k-1)/(2k). After compensating for that factor, the chance of
-- joint passage relative to independent passage is 4k(k-1)/(2k-1)^2.
theorem collision_penalty (k : Int) :
    (2*k-1)^2 - 4*k*(k-1) = 1 := by
  simp only [Int.pow_succ, Int.pow_zero, Int.one_mul, Int.sub_mul,
    Int.mul_sub, Int.mul_one, Int.mul_assoc, Int.mul_left_comm k 2]
  omega

-- At matched passage use D = (2k-1)^2. Joint passage is
-- 25/256 times (D-1)/D. Any positive denominator suffices.
theorem narrow_matched (D : Int) (h : 0 < D) :
    score 1 (256*D) (80*D) (25*(D-1)) < 0 := by
  have ⟨a,b,c⟩ := EchoContext.two
  rw [score,a,b,c]
  omega

-- Mean decision errors in units of 2^-44, multiplied by t.
-- The joint probability is j/(16t). Slopes come from the kernel check.
def copyLoss (t j : Int) := 3378606768128*t - 155713536*j
def resetLoss (t j : Int) := 3378832373747*t - 249647859*j

-- A single wide gate maximises joint passage. Any architecture with at
-- least two slots and no cheaper overhead has no lower total loss.
theorem frontier (t j overhead lower : Int) (ht : 0 < t)
    (hj : j ≤ 5*t) (ho : lower ≤ overhead) :
    resetLoss t (5*t) + lower ≤ min (copyLoss t j) (resetLoss t j) + overhead ∧
    (j < 5*t → resetLoss t (5*t) + lower <
      min (copyLoss t j) (resetLoss t j) + overhead) := by
  unfold resetLoss copyLoss
  omega

-- slot and opening prices in units of 2^-44. Multiply the ledger by
-- sixteen to clear the two opening probabilities 5/16 and 10/16.
theorem pay (slot opening : Int) :
    16*resetLoss 1 5 + 32*slot + 5*opening <
      16*copyLoss 1 0 + 16*slot + 10*opening ↔
    16*slot < 16362138816 + 5*opening := by
  unfold resetLoss copyLoss
  omega

end Unification.Signalling.EchoGates
