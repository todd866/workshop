import Unification.Signalling.TransferAge

/-! Ordered replacement writes a trace of spending into release readiness. -/
namespace Unification.Signalling.TransferWrite

-- Slot j was replaced when it lies in the first spent slots.
def write (spent : Nat) (js : List Nat) :=
  (js.filter fun j => decide (j < spent)).length

-- Probe n slots backwards from the nominal stopping point.
def band (base : Nat) : Nat → List Nat
  | 0 => []
  | n+1 => (base-(n+1)) :: band base n

theorem read (base spent n : Nat) (h : n ≤ base) :
    write spent (band base n) = n - (base-spent) := by
  induction n with
  | zero => simp [band,write]
  | succ n ih =>
    specialize ih (by omega)
    unfold write at *
    rw [band, List.filter_cons]
    split
    · simp only [List.length_cons]
      grind
    · grind

theorem sign (base spent n : Nat) (h : n ≤ base) (p : 0 < n) :
    write spent (band base n) < n ↔ spent < base := by
  rw [read base spent n h]
  omega

-- Under a baseline error, two populations are still separated if
-- the reference lies more than a band width above low and at most high.
theorem distinguish (base low high n : Nat)
    (h : low+n ≤ base) (k : base ≤ high) :
    write low (band base n) = 0 ∧ write high (band base n) = n := by
  rw [read base low n (by omega), read base high n (by omega)]
  omega

-- Expected count in units of 1/16, with probabilities 1/16 and 8/16.
def signal (n fresh : Nat) := fresh + 8*(n-fresh)

theorem response (base spent n : Nat) (h : n ≤ base) :
    signal n (write spent (band base n)) = n + 7*min n (base-spent) := by
  rw [read base spent n h]
  unfold signal
  omega

-- Given paired trials, a reader correct on both needs differing records.
theorem coupled (both one neither diff : Nat) (h : both ≤ diff) :
    2*both + one ≤ (both+one+neither) + diff := by omega

-- Union bound for the differing-record indicators in a finite coupling.
theorem unionCount (perSlot : List Nat) (limit diff : Nat)
    (cover : diff ≤ perSlot.sum) (bound : ∀ s ∈ perSlot, s ≤ limit) :
    diff ≤ perSlot.length * limit := by
  apply Nat.le_trans cover
  clear cover
  induction perSlot with
  | nil => simp
  | cons a xs ih =>
    specialize ih (by grind)
    have := bound a (by simp)
    rw [List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

end Unification.Signalling.TransferWrite
