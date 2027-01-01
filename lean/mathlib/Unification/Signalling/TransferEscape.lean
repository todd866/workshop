import Unification.Signalling.TransferMasking

/-! Signed escape certificate. Distances and errors share an integer scale. -/
namespace Unification.Signalling.TransferEscape
open TransferInstability

-- d is signed distance towards the proposed winner, h is the actual
-- deterministic increment and g the increment at the neutral pairing law.
theorem oriented (d e e' h g : Int) (he : 0 ≤ e) (hg : 0 ≤ g)
    (bias : 1000*(g-h) ≤ e)
    (track : 8*e' ≤ 5*e + 352*h.natAbs) :
    100*(potential (d+h) e' - potential d e) ≥ 20600*g + 8*e := by
  unfold potential
  omega

theorem amplify (d e v : Int) (he : 0 ≤ e)
    (g : Int) (slope : 1200000000000*g ≥ d)
    (advance : v ≥ potential d e + 206*g) (hd : 0 ≤ d) :
    10000000000000*v ≥ 10000000000001*potential d e := by
  unfold potential at *
  omega

theorem perturb (d e u f noise : Int) (shift : d ≤ u+noise)
    (track : f ≤ e+41*noise) :
    potential d e ≤ potential u f + 291*noise := by
  unfold potential
  omega

-- Discounting the one-step errors gives a pathwise budget.
def budgetLoss (loss : Nat → Int) (a b : Int) : Nat → Int
  | 0 => 0
  | i+1 => a*budgetLoss loss a b i + b^i*loss i

theorem accumulate (v loss : Nat → Int) (a b : Int) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (step : ∀ i, a*v i ≤ b*v (i+1)+loss i) (n : Nat) :
    a^n*v 0 ≤ b^n*v n + budgetLoss loss a b n := by
  induction n with
  | zero => simp [budgetLoss]
  | succ n ih =>
    have zn : 0 ≤ b^n := by
      clear ih
      induction n with
      | zero => simp
      | succ k hk => rw [Int.pow_succ]; exact Int.mul_nonneg hk hb
    have p := Int.mul_le_mul_of_nonneg_left ih ha
    have q := Int.mul_le_mul_of_nonneg_left (step n) zn
    rw [Int.mul_add, ← Int.mul_assoc, Int.mul_comm a (a^n), ← Int.pow_succ,
      Int.mul_left_comm a (b^n)] at p
    rw [Int.mul_add, ← Int.mul_assoc (b^n) b, ← Int.pow_succ] at q
    rw [budgetLoss, Int.pow_succ, Int.pow_succ]
    rw [Int.pow_succ] at p q
    omega

end Unification.Signalling.TransferEscape
