import Unification.Signalling.TransferRepair

/-! A sharp lower support bound for a pool of fair pairwise independent shocks. -/
namespace Unification.Signalling.TransferMutual
open Lean.Grind Std TransferRepair

-- Centered total shocks satisfy sum of squares = population times atom count.
theorem expansion (n : Rat) (xs : List Rat) :
    (xs.map (fun x => (x+1)*(n-x))).sum =
      n*xs.length+(n-1)*xs.sum-(xs.map (fun x => x*x)).sum := by
  induction xs with
  | nil => simp; grind
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    grind

theorem endpoints (n : Rat) (xs : List Rat)
    (bounds : ∀ x ∈ xs, -1 ≤ x ∧ x ≤ n)
    (zero : (xs.map (fun x => (x+1)*(n-x))).sum = 0) :
    ∀ x ∈ xs, x = -1 ∨ x = n := by
  have nn : ∀ ys : List Rat, (∀ x ∈ ys, -1 ≤ x ∧ x ≤ n) →
      0 ≤ (ys.map (fun x => (x+1)*(n-x))).sum := by
    intro ys h
    induction ys with
    | nil => simp
    | cons x ys ih =>
      simp at h
      have := ih h.2
      have := Rat.mul_nonneg (show 0 ≤ x+1 by grind) (show 0 ≤ n-x by grind)
      simp only [List.map_cons, List.sum_cons]
      grind
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp at bounds
    have := nn xs bounds.2
    have := Rat.mul_nonneg (show 0 ≤ x+1 by grind) (show 0 ≤ n-x by grind)
    simp only [List.map_cons, List.sum_cons] at zero
    have tail := ih bounds.2 (by grind)
    have head : x = -1 ∨ x = n := by
      by_cases h : x = -1
      · exact Or.inl h
      by_cases g : x = n
      · exact Or.inr g
      have := Rat.mul_pos (show 0 < x+1 by grind) (show 0 < n-x by grind)
      grind
    simp [head]
    exact tail

theorem forced (n : Rat) (xs : List Rat)
    (bounds : ∀ x ∈ xs, -1 ≤ x ∧ x ≤ n) (mean : xs.sum = 0)
    (second : (xs.map (fun x => x*x)).sum = n*xs.length) :
    ∀ x ∈ xs, x = -1 ∨ x = n := by
  apply endpoints n xs bounds
  rw [expansion, mean, second]
  grind

-- A solvent support forces a nonzero third moment at positive population > 1.
theorem third (n : Rat) (xs : List Rat)
    (ends : ∀ x ∈ xs, x = -1 ∨ x = n) :
    (xs.map (fun x => x*x*x)).sum =
      (n*n-n+1)*xs.sum + n*(n-1)*xs.length := by
  induction xs with
  | nil => simp; grind
  | cons x xs ih =>
    simp at ends
    have := ih ends.2
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    rcases ends.1 with e | e <;> subst x <;> grind

-- The third-moment deficit is a sum of nonnegative terms even without solvency.
def deficit (n : Rat) (xs : List Rat) :=
  (xs.map (fun x => (x+1)*(x+1)*(n-x))).sum

theorem certificate (n : Rat) (xs : List Rat) :
    deficit n xs = n*xs.length+(2*n-1)*xs.sum+
      (n-2)*(xs.map (fun x => x*x)).sum-(xs.map (fun x => x*x*x)).sum := by
  induction xs with
  | nil => simp [deficit]; grind
  | cons x xs ih =>
    unfold deficit at *
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    grind

theorem sharp (n : Rat) (xs : List Rat) (h : ∀ x ∈ xs, x ≤ n) :
    0 ≤ deficit n xs ∧ (deficit n xs = 0 → ∀ x ∈ xs, x = -1 ∨ x = n) := by
  induction xs with
  | nil => simp [deficit]
  | cons x xs ih =>
    simp at h
    obtain ⟨pos,tail⟩ := ih h.2
    have sq : 0 ≤ (x+1)*(x+1) := by
      by_cases a : 0 ≤ x+1
      · exact Rat.mul_nonneg a a
      have b : 0 ≤ -(x+1) := by grind
      have := Rat.mul_nonneg b b
      grind
    have := Rat.mul_nonneg sq (show 0 ≤ n-x by grind)
    have add : deficit n (x::xs) = (x+1)*(x+1)*(n-x)+deficit n xs := by
      simp [deficit]
    rw [add]
    refine ⟨by grind, ?_⟩
    intro zero
    have ht := tail (by grind)
    have head : x = -1 ∨ x = n := by
      by_cases z : x = -1
      · exact Or.inl z
      by_cases z' : x = n
      · exact Or.inr z'
      have strict : 0 < (x+1)*(x+1) := by
        by_cases a : 0 < x+1
        · exact Rat.mul_pos a a
        have b : 0 < -(x+1) := by grind
        have := Rat.mul_pos b b
        grind
      have := Rat.mul_pos strict (show 0 < n-x by grind)
      grind
    simp [head]
    exact ht

-- Uniformly choose 57 of 115 for a good shock in the ordinary state.
theorem fairPair :
    (1:Rat)/116 + 115/116*(57/115) = 1/2 ∧
    (1:Rat)/116 + 115/116*(57/115)*(56/114) = 1/4 := by grind

theorem covered (x : Rat) (hx : 1/115 < x) :
    0 < x-1/115 ∧ 115*available x (-1/115)+available x 1 = 116*x ∧
    115*available (-x) (1/115)+available (-x) (-1) = 0 := by
  unfold available
  grind

-- Clear the two denominators when parents are drawn after settlement.
def weight (n t x : Rat) := n*(n*x-1)*(t+n)+(n*x+n)*(t-1)

theorem realized (n t a b : Rat) :
    b*weight n t a-a*weight n t b = n*(n+1)*(a-b) := by
  unfold weight
  grind

end Unification.Signalling.TransferMutual
