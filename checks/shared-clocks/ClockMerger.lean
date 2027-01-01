import Mathlib

/-! Deterministic parts of CLOCK_MERGER.md. The probability, drift remainder
and almost-sure hypotheses are justified in the note. -/
namespace ClockMerger
open Filter Topology
noncomputable section

/-- Each lane has already shifted by the time the local rule is applied. -/
def advance (l r v x : ℤ) := (l+x, r+x, v+l+r+x)

def recover (l r v x : ℤ) := (l-x, r-x, v-l-r+x)

theorem undo (l r v x : ℤ) :
    let z := advance l r v x
    recover z.1 z.2.1 z.2.2 x = (l,r,v) := by
  simp [advance, recover]
  ring

theorem redo (l r v x : ℤ) :
    let z := recover l r v x
    advance z.1 z.2.1 z.2.2 x = (l,r,v) := by
  simp [advance, recover]
  ring

theorem reached (t n P r : ℕ) (ht : t < P) (hr : r + P ≤ n+1) :
    t + r ≤ n := by omega

theorem empty_exponent (n : ℕ) :
    (n+1) + 2 * ∑ i ∈ Finset.range (n+1), i = (n+1)^2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    nlinarith

/-- When the delays outside the shared core are maximal, receiver zero
gets the left endpoint and receiver one gets the right endpoint. -/
theorem two_cones (m p x t : ℤ) (hm : 0 ≤ m) (ht : t ≤ p)
    (edge : x < 1-m ∨ m < x → t = p) :
    (t + |x| ≤ m+p ↔ x = -m ∨ (1-m ≤ x ∧ x ≤ m)) ∧
    (t + |x-1| ≤ m+p ↔ x = m+1 ∨ (1-m ≤ x ∧ x ≤ m)) := by
  rw [abs_eq_max_neg, abs_eq_max_neg]
  omega

/-- At a return of the central walk the two endpoints can be opposite. -/
theorem opposed {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (v w z : E)
    (h : v = 0) (h' : z = -w) :
    ‖(v+w)-(v+z)‖ = 2*‖w‖ := by
  rw [h,h',zero_add,zero_add,sub_neg_eq_add,← two_smul ℝ w, norm_smul]
  norm_num

theorem norm_gap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v w : E) (hv : 0 < ‖v‖) (hw : 0 < ‖w‖) :
    ‖‖v‖⁻¹ • v - ‖w‖⁻¹ • w‖ ≤ 2 * ‖v-w‖ / ‖v‖ := by
  have h : ‖v‖⁻¹ • v - ‖w‖⁻¹ • w =
      ‖v‖⁻¹ • (v-w) + (‖v‖⁻¹ - ‖w‖⁻¹) • w := by
    rw [smul_sub, sub_smul]
    abel
  rw [h]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity), Real.norm_eq_abs,
      show ‖v‖⁻¹ - ‖w‖⁻¹ = (‖w‖ - ‖v‖)/(‖v‖*‖w‖) by field_simp,
      abs_div, abs_of_pos (mul_pos hv hw), abs_sub_comm]
  have h' := abs_norm_sub_norm_le v w
  field_simp
  linarith

theorem radial_drift (d j r : ℝ) :
    (d*j - 2*j) / (2*r^2) = (d-2)/2 * (j/r^2) := by ring

theorem angle_drift (d j r : ℝ) :
    (d*j - j) / r^2 = (d-1) * (j/r^2) := by ring

theorem leading_coefficient (d : ℝ) (hd : 2 < d) (a b : ℝ)
    (h : 1/2 = (d-2)/2 * a) (k : b = (d-1)*a) :
    b = (d-1)/(d-2) := by
  rw [k, eq_div_iff (by linarith : d-2 ≠ 0)]
  linear_combination -2 * (d-1) * h

/-- Abel summation. The number of impulses may differ at each step. -/
theorem batches (b w : ℕ → ℝ) (n : ℕ) :
    (∑ k ∈ Finset.range n, (b (k+1)-b k)*w k) =
    b n*w n - b 0*w 0 +
    ∑ k ∈ Finset.range n, b (k+1)*(w k-w (k+1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
    ring

theorem batch_limit (b w : ℕ → ℝ) (K : ℝ)
    (hb : ∀ n, |b n| ≤ K) (hw : Tendsto w atTop (𝓝 0))
    (hs : Summable fun n => |w n-w (n+1)|) :
    ∃ c : ℝ, Tendsto (fun n => ∑ k ∈ Finset.range n, (b (k+1)-b k)*w k)
      atTop (𝓝 c) := by
  have ht : Tendsto (fun n => b n*w n) atTop (𝓝 0) := by
    apply squeeze_zero_norm (a := fun n => K*|w n|)
    · intro n
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (hb n) (abs_nonneg _)
    · simpa using hw.abs.const_mul K
  have hu : Summable (fun n => b (n+1)*(w n-w (n+1))) := by
    apply Summable.of_norm_bounded (hs.mul_left K)
    intro n
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (hb (n+1)) (abs_nonneg _)
  refine ⟨0 - b 0*w 0 + ∑' n, b (n+1)*(w n-w (n+1)), ?_⟩
  simp_rw [batches]
  exact (ht.sub_const (b 0*w 0)).add hu.hasSum.tendsto_sum_nat

theorem late_intervals (H G : ℕ → ℝ) (c : ℝ)
    (h : Tendsto (fun k => H k-G k) atTop (𝓝 c)) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
    |(H m-H n) - (G m-G n)| < ε := by
  intro ε he
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp h (ε/2) (half_pos he)
  refine ⟨N, fun m hm n hn => ?_⟩
  have hm' := hN m hm
  have hn' := hN n hn
  rw [Real.dist_eq, abs_lt] at hm' hn'
  rw [abs_lt]
  constructor <;> linarith

end
end ClockMerger

#print axioms ClockMerger.undo
#print axioms ClockMerger.redo
#print axioms ClockMerger.reached
#print axioms ClockMerger.empty_exponent
#print axioms ClockMerger.two_cones
#print axioms ClockMerger.opposed
#print axioms ClockMerger.norm_gap
#print axioms ClockMerger.radial_drift
#print axioms ClockMerger.angle_drift
#print axioms ClockMerger.leading_coefficient
#print axioms ClockMerger.batches
#print axioms ClockMerger.batch_limit
#print axioms ClockMerger.late_intervals
