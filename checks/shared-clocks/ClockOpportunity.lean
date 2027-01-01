import Mathlib

/-! Conditional opportunities and the absence of an absolute first
founder under integer-shift invariance. See CLOCK_SEED.md §6. -/
namespace ClockOpportunity
open Real Finset Filter Topology
noncomputable section

/-- S n is the probability of no success in the first n opportunities.
h n is the conditional success chance given survival to that opportunity.
Use any value in [0,1] after survival has reached zero. -/
structure Trials where
  S : ℕ → ℝ
  h : ℕ → ℝ
  start : S 0 = 1
  nonneg : ∀ n, 0 ≤ h n
  prob : ∀ n, h n ≤ 1
  nextS : ∀ n, S (n+1) = S n * (1-h n)

namespace Trials
variable (t : Trials)

theorem survival_nonneg (n : ℕ) : 0 ≤ t.S n := by
  induction n with
  | zero => rw [t.start]; exact zero_le_one
  | succ n ih => rw [t.nextS]; exact mul_nonneg ih (sub_nonneg.mpr (t.prob n))

theorem exp_bound (n : ℕ) :
    t.S n ≤ exp (-(∑ j ∈ range n, t.h j)) := by
  induction n with
  | zero => simp [t.start]
  | succ n ih =>
    rw [t.nextS, sum_range_succ, neg_add, exp_add]
    exact mul_le_mul ih (by linarith [add_one_le_exp (-t.h n)])
      (sub_nonneg.mpr (t.prob n)) (exp_pos _).le

theorem eventually_succeeds
    (diverges : Tendsto (fun n => ∑ j ∈ range n, t.h j) atTop atTop) :
    Tendsto t.S atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    _ t.survival_nonneg t.exp_bound
  exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp diverges)

theorem harmonic (law : ∀ j, t.h j = 1/((j:ℝ)+2)) (n : ℕ) :
    t.S n = 1/((n:ℝ)+1) := by
  induction n with
  | zero => simp [t.start]
  | succ n ih =>
    rw [t.nextS, law, ih, Nat.cast_succ]
    field_simp
    ring

theorem square (law : ∀ j, t.h j = 1/((j:ℝ)+2)^2) (n : ℕ) :
    t.S n = ((n:ℝ)+2)/(2*((n:ℝ)+1)) := by
  induction n with
  | zero => rw [t.start]; norm_num
  | succ n ih =>
    rw [t.nextS, law, ih, Nat.cast_succ]
    field_simp
    ring

theorem square_floor (law : ∀ j, t.h j = 1/((j:ℝ)+2)^2) (n : ℕ) :
    1/2 < t.S n := by
  rw [t.square law, lt_div_iff₀ (by positivity)]
  linarith

end Trials

/-- The events "the very first successful founder was at j" are disjoint.
A translation-invariant law assigns the same mass to all of them. -/
theorem no_first (mass : ℤ → ℝ) (nonneg : ∀ j, 0 ≤ mass j)
    (stationary : ∀ i j, mass i = mass j)
    (disjoint : ∀ n : ℕ, ∑ j ∈ range n, mass (j : ℤ) ≤ 1) (k : ℤ) :
    mass k = 0 := by
  by_contra h
  have hp : 0 < mass k := lt_of_le_of_ne (nonneg k) (Ne.symm h)
  obtain ⟨n,hn⟩ := exists_nat_gt (1 / mass k)
  rw [div_lt_iff₀ hp] at hn
  have he : ∑ j ∈ range n, mass (j : ℤ) = (n:ℝ)*mass k := by
    calc
      _ = ∑ _j ∈ range n, mass k := sum_congr rfl (fun j _ => stationary _ _)
      _ = _ := by simp
  exact (not_lt.mpr (disjoint n)) (he.symm ▸ hn)

open MeasureTheory

/-- 'founder j' is the event that a successful founder occurs at j. -/
def firstAt {Ω : Type*} (founder : ℤ → Set Ω) (j : ℤ) : Set Ω :=
  {ω | ω ∈ founder j ∧ ∀ i < j, ω ∉ founder i}

theorem first_disjoint {Ω : Type*} (founder : ℤ → Set Ω) :
    Pairwise (Function.onFun Disjoint (firstAt founder)) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro ω hi hj
  rcases lt_or_gt_of_ne hij with h|h
  · exact hj.2 i h hi.1
  · exact hi.2 j h hj.1

theorem stationary_no_first {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (founder : ℤ → Set Ω)
    (meas : ∀ j, MeasurableSet (firstAt founder j))
    (stat : ∀ i j, μ (firstAt founder i) = μ (firstAt founder j)) :
    μ (⋃ j, firstAt founder j) = 0 := by
  have bound (n : ℕ) : ∑ j ∈ range n, μ.real (firstAt founder (j : ℤ)) ≤ 1 := by
    have hd : (↑(range n) : Set ℕ).PairwiseDisjoint
        (fun j => firstAt founder (j : ℤ)) := by
      intro i _ j _ hij
      exact first_disjoint founder (by exact_mod_cast hij : (i:ℤ) ≠ (j:ℤ))
    rw [← measureReal_biUnion_finset hd (fun j _ => meas _)]
    rw [measureReal_def]
    exact (ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one).trans
      ENNReal.toReal_one.le
  have hn := no_first (fun j => μ.real (firstAt founder j)) (fun _ => measureReal_nonneg)
    (fun i j => by simp only [measureReal_def, stat i j]) bound
  apply measure_iUnion_null
  intro j
  exact (measureReal_eq_zero_iff).mp (hn j)

end
end ClockOpportunity
#print axioms ClockOpportunity.Trials.survival_nonneg
#print axioms ClockOpportunity.Trials.exp_bound
#print axioms ClockOpportunity.Trials.eventually_succeeds
#print axioms ClockOpportunity.Trials.harmonic
#print axioms ClockOpportunity.Trials.square
#print axioms ClockOpportunity.Trials.square_floor
#print axioms ClockOpportunity.no_first
#print axioms ClockOpportunity.first_disjoint
#print axioms ClockOpportunity.stationary_no_first
