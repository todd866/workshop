import Mathlib

/- Conditional finite calculations in KIT_TRAP.md. No PDE imports. -/
namespace KitTrap
open Finset
noncomputable section

/-- A completed circuit and one partial circuit. -/
theorem band {a b j : ℤ} (ha : j ≤ a ∧ a ≤ j+1) (hb : j ≤ b ∧ b ≤ j+1) :
    -1 ≤ a-b ∧ a-b ≤ 1 := by omega

/-- Sum the tagged states with a fixed vertex word, from the open path
through all the closed depths. -/
theorem tagged_block (a h : ℕ) :
    ∑ i ∈ range (h+1), (2:ℝ)^(a+i) = 2^(a+h+1) - 2^a := by
  induction h with
  | zero => simp [pow_succ]; ring
  | succ h ih => rw [sum_range_succ, ih, ← Nat.add_assoc, pow_succ _ (a+h+1)]; ring

theorem plain_block (h : ℕ) : ∑ _i ∈ range (h+1), (1:ℝ) = h+1 := by simp

/-- Extending a vertex word uses one unused inlet. -/
theorem choices (n k : ℕ) :
    n.descFactorial (k+1) = (n-k)*n.descFactorial k := by
  rw [Nat.descFactorial_succ]

/-- Count of disjoint word families relative to a spanning one. -/
theorem missing (n d : ℕ) (hd : d ≤ n) :
    n.descFactorial (n-d) * d.factorial = n.factorial := by
  simpa [Nat.sub_sub_self hd, Nat.mul_comm] using
    Nat.factorial_mul_descFactorial (Nat.sub_le n d)

def r : ℝ := 2/3

/-- Superharmonic barrier for a closed branch with arbitrary waiting. -/
theorem barrier (i : ℕ) {u d : ℝ} (h : 3*d ≤ 2*u) :
    u*r^(i+2) + d*r^i + (1-u-d)*r^(i+1) ≤ r^(i+1) := by
  have hp : 0 ≤ r^i := by unfold r; positivity
  rw [pow_succ _ (i+1), pow_succ _ i]
  unfold r at *
  nlinarith [mul_le_mul_of_nonneg_right h hp]

theorem reach_top {p : ℝ} (h : p ≤ r^1) : (1:ℝ)/3 ≤ 1-p := by
  unfold r at h
  norm_num at h
  linarith

/-- On a departure from a saturated smaller loop the probability of
reopening it before returning is at most r^(h-1). -/
theorem rare_return {p : ℝ} {a b : ℕ} (hab : a ≤ b) (h : p ≤ r^b) : p ≤ r^a := by
  exact h.trans (pow_le_pow_of_le_one (by unfold r; norm_num) (by unfold r; norm_num) hab)

/-- The next non-retreating push has d fresh targets and one possible closure.
A failed closure returns to the original decision, with escape chance at most x. -/
theorem trial {x d : ℝ} (hd : 0 < d) (h : (d+1)*x ≤ d+(2/3)*x) :
    x ≤ d/(d+1/3) := by
  rw [le_div_iff₀ (by positivity)]
  linarith

theorem cube_step {d : ℝ} (hd : 0 < d) :
    (d/(d+1/3))^3 ≤ d/(d+1) := by
  field_simp
  nlinarith [sq_nonneg d]

theorem bypass (D : ℕ) :
    (D+1:ℝ) * (∏ i ∈ range D, ((i:ℝ)+1)/(i+1+1/3))^3 ≤ 1 := by
  induction D with
  | zero => simp
  | succ D ih =>
    rw [prod_range_succ, mul_pow]
    push_cast
    have h := cube_step (d := (D:ℝ)+1) (by positivity)
    rw [le_div_iff₀ (by positivity)] at h
    let p := (∏ i ∈ range D, ((i:ℝ)+1)/(i+1+1/3))^3
    have hp : 0 ≤ p := by unfold p; positivity
    change (D+1:ℝ)*p ≤ 1 at ih
    change ((D:ℝ)+1+1)*(p*_) ≤ 1
    nlinarith only [ih, mul_le_mul_of_nonneg_left h hp]

/-- Allow repeated launches from a path of k edges. All rates below are
in units of the common edge conductance. -/
theorem wait_identity {t old delay rate targets : ℝ}
    (h : (1+rate+rate*targets)*t = 1 + old + t + rate*(delay+t)) :
    rate*targets*t = 1+old+rate*delay := by linarith

/-- For one tag, with at least one fresh site, the expected wait on this
level is at most the previous wait plus a uniform bound for this excursion. -/
theorem plain_step {old t d h M : ℝ} (ht : 0 ≤ t) (hd : 1 ≤ d)
    (hw : d*t = 1+old+h) (hm : 1+h ≤ M) : t ≤ old+M := by
  nlinarith

theorem plain_sum {M : ℝ} (t : ℕ → ℝ) (h0 : t 0 ≤ M)
    (h : ∀ i, t (i+1) ≤ t i + M) (n : ℕ) :
    ∑ i ∈ range n, t i ≤ (n:ℝ)*(n+1)/2*M := by
  have term (i : ℕ) : t i ≤ (i+1:ℝ)*M := by
    induction i with
    | zero => simpa using h0
    | succ i ih => push_cast; linarith [h i]
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ]; push_cast; linarith [term n]

end
end KitTrap
