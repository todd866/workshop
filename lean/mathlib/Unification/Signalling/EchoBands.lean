import Unification.Signalling.EchoQuorum

/-! Reuse the previous weights at ten times their size below ten
percent. Above ten percent, count just the two target types. -/
namespace Unification.Signalling.EchoBands
open EchoQuorum

def earlyTerm (i : Nat) :=
  let a := 10 * weight i
  a * (2*scale - a)

def earlyCheck (i : Nat) : Bool :=
  let f := (rows.getD i (0,0)).1
  let D := 70383747074673 - 4*2000000000
  let sum := 499995*earlyTerm i + earlyTerm (i ^^^ 1) + earlyTerm (i ^^^ 2) +
    earlyTerm (i ^^^ 4) + earlyTerm (i ^^^ 8) + earlyTerm (i ^^^ 16)
  decide (10*weight i ≤ 15000000000000000 ∧
    D * (2*scale) * 500000 * (200001*(10*weight i) + 200000*500000) ≤
    200000 * f * sum)

theorem early : (List.range 32).all earlyCheck = true := by decide

-- A direct bound with a variable integer block length.
theorem double (x : Nat → Nat) (n : Nat)
    (step : ∀ i < n, n*x i+x i ≤ n*x (i+1)) (hn : 0 < n) :
    2*x 0 ≤ x n := by
  have h : ∀ j ≤ n, n*x 0+j*x 0 ≤ n*x j ∧ x 0 ≤ x j := by
    intro j hj
    induction j with
    | zero => simp
    | succ j ih =>
      obtain ⟨a,b⟩ := ih (by omega)
      have last := step j (by omega)
      rw [Nat.succ_mul]
      exact ⟨by omega, Nat.le_of_mul_le_mul_left (by omega : n*x 0 ≤ n*x (j+1)) hn⟩
  have last := (h n (by omega)).1
  apply Nat.le_of_mul_le_mul_left _ hn
  rw [show 2*x 0 = x 0+x 0 by omega, Nat.mul_add]
  exact last

-- For p at least 3/5 and t=209/10^7, the log bound contributes
-- a factor (1-t/2) + (3/10)t(1-t/2)^2.
theorem retain :
    let d : Nat := 20000000
    let b := d-209
    (10*b*d^2 + 6*209*b^2)*10000042 ≥ 10*d^3*10000000 := by decide

theorem entry_bound :
    64*9993*(20000000-209) ≥ 6395*100*20000000 := by decide

end Unification.Signalling.EchoBands
