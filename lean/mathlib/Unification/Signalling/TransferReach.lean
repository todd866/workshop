import Unification.Signalling.TransferMutual

/-! Generating a solvent repair law requires influence across a population. -/
namespace Unification.Signalling.TransferReach
open Lean.Grind Std TransferMutual

-- One coordinate resampling changes at most b signs, hence the total by at most 2b.
-- A path records the successive output totals, including the final value.
def narrow (b : Rat) (x : Rat) : List Rat → Prop
  | [] => True
  | y :: ys => y-x ≤ 2*b ∧ x-y ≤ 2*b ∧ narrow b y ys

theorem constant (n b x : Rat) (ys : List Rat) (small : 2*b < n+1)
    (start : x = -1 ∨ x = n) (ends : ∀ y ∈ ys, y = -1 ∨ y = n)
    (path : narrow b x ys) : ∀ y ∈ ys, y = x := by
  induction ys generalizing x with
  | nil => simp
  | cons y ys ih =>
    rw [narrow] at path
    have hy := ends y (by simp)
    have e : y = x := by grind
    have tail := ih y hy (by intro z hz; exact ends z (by simp [hz])) path.2.2
    intro z hz
    rcases List.mem_cons.mp hz with h | h
    · exact h.trans e
    · exact (tail z h).trans e

theorem reach (n b : Rat) (xs ys : List Rat)
    (bounds : ∀ x ∈ xs, -1 ≤ x ∧ x ≤ n) (mean : xs.sum = 0)
    (second : (xs.map (fun x => x*x)).sum = n*xs.length)
    (support : ∀ y ∈ ys, y ∈ xs) (path : narrow b (-1) ys)
    (finish : n ∈ ys) : n+1 ≤ 2*b := by
  have h := forced n xs bounds mean second
  refine Classical.byContradiction fun bad => ?_
  have := constant n b (-1) ys (by grind) (Or.inl rfl)
    (fun y hy => h y (support y hy)) path n finish
  have := bounds n (support n finish)
  have hstep : -1 ≤ n := by grind
  have : 0 ≤ b := by
    cases ys with
    | nil => simp at finish
    | cons y ys => rw [narrow] at path; grind
  grind

theorem ring (t : Nat) (h : 115+1 ≤ 2*(2*t+1)) : 29 ≤ t := by omega

-- Alternate signs on a permutation of the real sites, starting with a debit.
def ordinary : Nat → Int
  | 0 => 0
  | 1 => -1
  | j+2 => ordinary j

theorem alternating (m : Nat) : ordinary (2*m+1) = -1 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [show 2*(m+1)+1 = (2*m+1)+2 by omega, ordinary]
    exact ih

-- Under a uniform rank order, one extra draw wins with weight 1/(2m+2).
theorem fair (m : Rat) :
    1 + m = (2*m+2)/2 ∧
    2*m + m*(m-1) = (2*m+2)*(2*m)/4 := by grind

-- If the pulse has probability p, fairness for one site already pins p.
theorem pulse (m p : Rat) (h : p*(2*m+1)+(1-p)*m = (2*m+1)/2) :
    (2*m+2)*p = 1 := by grind

end Unification.Signalling.TransferReach
