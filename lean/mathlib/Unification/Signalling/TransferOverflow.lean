import Unification.Signalling.TransferPayer

/-! Independent trials on excess stock, with a charge even on redundant successes. -/
namespace Unification.Signalling.TransferOverflow
open TransferPayer

-- Price 1/9 in units of 1/36864. Probability p = a/n.
def passive (a n : Int) :=
  92 * (five 2 1 740 136 * a*n - 4096*a*n) +
  36 * (six 2 1 740 276 * (n*n-(n-a)*(n-a)) - 4096*2*a*n)

def blind (a n : Int) :=
  (92 * five 2 1 740 136 + 36 * six 2 1 740 276 - 128*4096)*a*n

theorem blindLoss (a n : Int) (ha : 0 < a) (hn : 0 < n) : blind a n < 0 := by
  have eq : blind a n = -2560*(a*n) := by unfold blind five six; grind
  have := Int.mul_pos ha hn
  omega

theorem curve (a n : Int) : passive a n = a*(56336*n-206352*a) := by
  unfold passive five six
  grind

theorem profitable (a n : Int) (ha : 0 < a) :
    0 < passive a n ↔ 206352*a < 56336*n := by
  rw [curve]
  constructor
  · intro h
    apply Classical.byContradiction
    intro h'
    have := Int.mul_le_mul_of_nonneg_left (show 56336*n-206352*a ≤ 0 by omega)
      (show 0 ≤ a by omega)
    rw [Int.mul_zero] at this
    omega
  · intro h
    exact Int.mul_pos ha (by omega)

theorem peak (a n : Int) :
    56336*56336*n*n - 4*206352*passive a n =
      (56336*n-2*206352*a)*(56336*n-2*206352*a) := by
  rw [curve]
  grind

-- A count-blind trial before *each* excess unit can outperform a single
-- trial per eligible reader, even though certain activation wastes stock.
theorem exampleRates : 0 < passive 1 8 ∧ passive 1 1 < 0 := by decide

end Unification.Signalling.TransferOverflow
