import Unification.Signalling.ReaderAcquisition

/-! One reserve, priced in 1/40000 of the preceding model's units.
Gains are incremental to the no-reader baseline. -/
namespace Unification.Signalling.SharedReserve

open ReaderAcquisition

/-- The same old task runs under both policies. Its receipts and
existing upkeep cancel when comparing the first new response. -/
theorem incremental (income oldBill shared cost : Int) :
    income - oldBill < income + rowGain - (oldBill + (4-shared)*cost) ↔
    (4-shared)*cost < rowGain := by omega

theorem reuse_required (shared : Int) :
    (4-shared)*88000 < rowGain ↔ 2 ≤ shared := by
  rw [row_value]
  omega

/-- Even a profitable change must be paid before harvest. -/
def step (reserve bill receipts next : Int) : Prop :=
  bill ≤ reserve ∧ next = reserve - bill + receipts

/-- Install one, wait twice, install another, wait, then add the first row.
Two old sensors cost 160000 to keep and two new ones cost 176000. -/
theorem schedule :
    step 88000 88000 120000 120000 ∧
    step 120000 80000 120000 160000 ∧
    step 160000 80000 120000 200000 ∧
    step 200000 168000 240000 272000 ∧
    step 272000 160000 240000 352000 ∧
    step 352000 336000 (240000+rowGain) 434430 := by
  rw [row_value]
  unfold step
  omega

/-- Once the earlier task disappears, how many rounds with only one
row can elapse before the next prepayment? -/
theorem delay (reserve rounds : Int) :
    320000 ≤ reserve + rounds*(rowGain-320000) ↔
    320000 + rounds*141570 ≤ reserve := by
  rw [row_value]
  omega

theorem first_window (rounds : Int) (h : 0 ≤ rounds) :
    320000 ≤ 434430 + rounds*(rowGain-320000) ↔ rounds = 0 := by
  rw [delay]
  omega

/-- After the second row, upkeep alone cannot exhaust a funded reader
while the same deterministic receipts recur. -/
theorem renewal (initial : Int) (funded : 320000 ≤ initial)
    (stock : Nat → Int) (start : stock 0 = initial)
    (rows : Nat → Int) (active : ∀ t, 2 ≤ rows t)
    (ledger : ∀ t, stock (t+1) = stock t - 320000 + rows t * rowGain)
    (t : Nat) : 320000 ≤ stock t ∧ initial + 36860*(t:Int) ≤ stock t := by
  rw [row_value] at ledger
  induction t with
  | zero => simp [start, funded]
  | succ t ih =>
    have update := ledger t
    have := active t
    omega

end Unification.Signalling.SharedReserve
