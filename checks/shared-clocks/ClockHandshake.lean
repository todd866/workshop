import Mathlib

namespace ClockHandshake

-- A local port flips after use. A slip flips every port at the chosen end.
def out (x a : Bool) := xor x a

theorem phase (x y a b g h : Bool) (ok : xor a b = xor g h) :
    out x a = out y b ↔ xor x g = xor y h := by
  revert ok; decide +revert

theorem invariant (a b : Bool) : xor (!a) (!b) = xor a b := by decide +revert
theorem repeatUse (x a : Bool) : out x (!a) = !(out x a) := by decide +revert

theorem repair (x y a b : Bool) (bad : out x a ≠ out y b) :
    out (!x) (!a) = out y (!b) ∧ out x (!a) = out (!y) (!b) := by
  revert bad; decide +revert

theorem triangle (x y z : Bool) :
    xor (xor x y) (xor (xor y z) (xor z x)) = false := by decide +revert

def H (n x : ℚ) := x*(n-x)
theorem drift (n x : ℚ) : (H n (x-1) + H n (x+1))/2 = H n x - 1 := by
  unfold H
  ring

theorem mean (x : ℚ) : ((x-1)+(x+1))/2=x := by ring

theorem telescope (v m : ℕ → ℚ) (step : ∀ t, v (t+1) + m t = v t)
    (k : ℕ) : v k + ∑ t ∈ Finset.range k, m t = v 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    linarith [step k]

-- All subsets of incident links can have advanced since a given state.
theorem bits {S : Type} [Fintype S] (d : ℕ)
    (reach : (Fin d → Bool) → S) (answer : S → Fin d → Bool)
    (h : ∀ p i, answer (reach p) i = p i) : 2^d ≤ Fintype.card S := by
  have hi : Function.Injective reach := by
    intro p q he
    funext i
    rw [← h p i, he, h]
  simpa using Fintype.card_le_of_injective reach hi

theorem surplus (n x L c : ℚ) (h : 3*H n x < L*(1-c)) :
    L < L*(2-c) - 2*H n x - H n x := by linarith

end ClockHandshake
