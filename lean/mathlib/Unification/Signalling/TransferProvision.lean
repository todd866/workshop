import Unification.Signalling.TransferUpkeep

/-! A local purchasing decision before source availability is known. -/
namespace Unification.Signalling.TransferProvision
open Lean.Grind Std

-- One more independent source pays after a repeated draw, but not
-- after two distinct draws. Cancel the parent's positive class factor.
theorem incentives (c : Rat) :
    (3/4 < (1-c)*(15/16) ∧ (1-c)*(63/64) < 15/16) ↔
    1/21 < c ∧ c < 1/5 := by grind

-- k existing sources, probability inv of a duplicate.
theorem drift (k inv : Rat) (id : k*inv = 1) :
    inv*(k+1)^2+(1-inv)*k^2 = k^2+2+inv := by grind

-- Iteration uses E[K²] and E[K]. A new source increments both.
theorem moments (m v : Nat → Rat) (one : m 0 = 1) (start : v 0 = 1)
    (step : ∀ i, v (i+1)-v i = 2+(m (i+1)-m i)) (n : Nat) :
    v n = 2*(n:Rat)+m n := by
  induction n with
  | zero => grind
  | succ n ih => have := step n; grind

-- The time to reach k+1 is a sum of geometric waits with success 1/j.
theorem waiting (m v : Nat → Rat) (init : m 0 = 0) (zero : v 0 = 0)
    (mean : ∀ j, m (j+1) = m j + (j:Rat)+1)
    (variance : ∀ j, v (j+1) = v j + (j:Rat)*((j:Rat)+1)) (n : Nat) :
    2*m n = (n:Rat)*((n:Rat)+1) ∧
    3*v n = (n:Rat)*((n:Rat)+1)*((n:Rat)-1) := by
  induction n with
  | zero => grind
  | succ n ih => have := mean n; have := variance n; grind

-- Even the less productive class averages above
-- 21/20 on two distinct draws, using the same conditional slots.
theorem spare :
    (21/20 : Rat) < (15/16)*(6/7)*(999/1000)/(1+(12/1000)*(729/1000))/(3/4) := by
  decide +kernel

theorem growth (n k total : Rat) (hn : 0 ≤ n) (few : 100*k ≤ n)
    (paid : (21/20)*(n-k) ≤ total) : (103/100)*n ≤ total := by grind

-- At most two old labels per earlier family. The union bound over
-- both fresh probes costs at most four times the opening probability.
theorem overlap (k hits : Nat) (n : hits ≤ 2) (le : hits ≤ k) :
    k*k - (k-hits)*(k-hits) ≤ 4*k := by
  rcases (show hits = 0 ∨ hits = 1 ∨ hits = 2 by omega) with h | h | h
  · subst hits; simp
  · subst hits
    obtain ⟨j,hj⟩ : ∃ j, k = j+1 := ⟨k-1, by omega⟩
    subst k
    simp [Nat.add_mul, Nat.mul_add]
    omega
  · subst hits
    obtain ⟨j,hj⟩ : ∃ j, k = j+2 := ⟨k-2, by omega⟩
    subst k
    simp [Nat.add_mul, Nat.mul_add]
    omega

-- With hidden labels the agent can still know k. Multiply both
-- expected payoffs by k before comparing at cost 1/8.
theorem blind (k : Rat) :
    (k-1)*(15/16)+3/4 < (7/8)*((k-1)*(63/64)+15/16) ↔ 13*k < 25 := by
  grind

end Unification.Signalling.TransferProvision
