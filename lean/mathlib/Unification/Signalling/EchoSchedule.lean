import Unification.Signalling.EchoRenew

/-! A binary record used once to choose between equal-cost continuations.
Entries count successful paths under a common denominator. -/
namespace Unification.Signalling.EchoSchedule

-- First row (a,b) and second row (c,d) correspond to the two records.
theorem gain (a b c d : Nat) (h : b ≤ a) (k : c ≤ d) :
    max a b + max c d = max (a+c) (b+d) + min (a-b) (d-c) := by
  omega

theorem price (a b c d fee : Nat) (h : b ≤ a) (k : c ≤ d) :
    max (a+c) (b+d) + fee < max a b + max c d ↔
    b + fee < a ∧ c + fee < d := by
  omega

theorem useless (a b c d : Nat) :
    max a b + max c d = max (a+c) (b+d) ↔
    (b ≤ a ∧ d ≤ c) ∨ (a ≤ b ∧ c ≤ d) := by
  omega

-- Symmetric independent record flips, probability e/n.
theorem noisy (a b c d n e : Nat) (h : e ≤ n) :
    (n-e)*a+e*c + (e*b+(n-e)*d) + e*(a+d) =
    n*(a+d)+e*(b+c) := by
  have ha : (n-e)*a+e*a = n*a := by rw [← Nat.add_mul, Nat.sub_add_cancel h]
  have hd : (n-e)*d+e*d = n*d := by rw [← Nat.add_mul, Nat.sub_add_cancel h]
  simp only [Nat.mul_add]
  omega

end Unification.Signalling.EchoSchedule
