import Mathlib
namespace ActionSurvival
open Finset Real

-- q is the dimensionless product of the loss rate and tick interval.
noncomputable def loss (q k : ℝ) := 1-1/(1+q*k)

theorem split (q k : ℝ) (hq : 0 < q) (hk : 0 < k) :
    loss q k / k^2 = q/k - q^2/(1+q*k) := by
  unfold loss
  field_simp
  ring

theorem harmonic (q : ℝ) (n : ℕ) (hq : 0 < q) :
    q*(∑ j ∈ range n, 1/((j:ℝ)+1)) - n*q^2 ≤
      ∑ j ∈ range n, loss q (j+1) / ((j:ℝ)+1)^2 := by
  rw [mul_sum, show (n:ℝ)*q^2 = ∑ _j ∈ range n, q^2 by simp, ← sum_sub_distrib]
  apply sum_le_sum
  intro j _
  rw [split q _ hq (by positivity), ← mul_div_assoc, mul_one]
  exact sub_le_sub_left (div_le_self (by positivity) (by nlinarith [(show 0 ≤ q*((j:ℝ)+1) by positivity)])) _

theorem logLower (q : ℝ) (n : ℕ) (hq : 0 < q)
    (lo : 1/q ≤ (n:ℝ)+1) (hi : (n:ℝ)*q ≤ 1) :
    q*(log (1/q)-1) ≤ ∑ j ∈ range n, loss q (j+1) / ((j:ℝ)+1)^2 := by
  apply le_trans _ (harmonic q n hq)
  have h : ∀ m : ℕ, log ((m:ℝ)+1) ≤ ∑ j ∈ range m, 1/((j:ℝ)+1) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ, Nat.cast_succ]
      have b := log_le_sub_one_of_pos (show 0 < ((m:ℝ)+1+1)/(m+1) by positivity)
      rw [log_div (by positivity) (by positivity),
          show ((m:ℝ)+1+1)/(m+1)-1 = 1/(m+1) by field_simp; ring] at b
      linarith
  have t := (log_le_log (by positivity) lo).trans (h n)
  nlinarith [mul_le_mul_of_nonneg_left t hq.le, mul_le_mul_of_nonneg_right hi hq.le]

theorem finiteBudget {ι : Type} [Fintype ι] (p x : ι → ℝ) (n : ℕ)
    (hp : ∀ i, 0 ≤ p i) (hx : ∀ i, 0 ≤ x i) (mass : ∑ i, p i = 1)
    (kernel : ∀ i j, (∑ k ∈ range n,
      (1-cos (((k:ℝ)+1)*(x i-x j))) / ((k:ℝ)+1)^2) ≤ π/2*|x i-x j|) :
    (∑ i, p i * ∑ j, p j * ∑ k ∈ range n,
      (1-cos (((k:ℝ)+1)*(x i-x j))) / ((k:ℝ)+1)^2) ≤ π*(∑ i, p i*x i) := by
  calc
    _ ≤ ∑ i, p i * ∑ j, p j * (π/2*(x i+x j)) := by
      apply sum_le_sum
      intro i _
      apply mul_le_mul_of_nonneg_left _ (hp i)
      apply sum_le_sum
      intro j _
      apply mul_le_mul_of_nonneg_left _ (hp j)
      apply (kernel i j).trans
      exact mul_le_mul_of_nonneg_left (abs_sub_le_iff.mpr
        ⟨by linarith [hx j], by linarith [hx i]⟩) (by positivity)
    _ = _ := by
      simp_rw [mul_add, mul_left_comm (p _) (π/2), sum_add_distrib, ← mul_sum,
        ← sum_mul, mass, one_mul]
      simp_rw [mul_add, mul_left_comm (p _) (π/2), sum_add_distrib, ← mul_sum,
        ← sum_mul, mass, one_mul]
      ring

theorem coefficient (dt d m : ℝ) (hd : 0 < d) (ht : 0 < dt)
    (n : ℕ) (lo : 1/(d*dt) ≤ (n:ℝ)+1) (hi : (n:ℝ)*(d*dt) ≤ 1)
    (budget : (∑ j ∈ range n, loss (d*dt) (j+1) / ((j:ℝ)+1)^2) ≤ π*(dt*m)) :
    d/π*(log (1/(d*dt))-1) ≤ m := by
  have h := (logLower _ n (mul_pos hd ht) lo hi).trans budget
  rw [div_mul_eq_mul_div, div_le_iff₀ pi_pos]
  apply le_of_mul_le_mul_left _ ht
  linarith

theorem wrap (x : ℝ) (k n : ℤ) :
    cos (k*(x-2*π*n)) = cos (k*x) := by
  rw [show (k:ℝ)*(x-2*π*n) = k*x - ((k*n:ℤ):ℝ)*(2*π) by push_cast; ring]
  exact cos_sub_int_mul_two_pi _ _

theorem upper (d dt m : ℝ) (hd : 0 < d) (ht : 0 < dt)
    (est : m ≤ d/2 + d/π*log ((2*π/dt)/d) + d/π) :
    m ≤ d/π*log (1/(d*dt)) + d*(1/2 + (1+log (2*π))/π) := by
  apply est.trans
  rw [show (2*π/dt)/d = (2*π)*(1/(d*dt)) by field_simp,
      log_mul (by positivity) (by positivity)]
  exact le_of_eq (by ring)

theorem invariant (N d dt m : ℝ) (h : 0 < N) :
    (d/N)*(N*dt) = d*dt ∧ N*(m/N) = m := by
  constructor <;> field_simp

end ActionSurvival
