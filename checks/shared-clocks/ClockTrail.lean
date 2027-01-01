import Mathlib

/-! CLOCK_TRAIL.md. Finite-history bookkeeping, bounds on the record,
and convergence given the analytic estimates. -/
namespace ClockTrail
open Filter Topology
noncomputable section

abbrev Word := ℕ → Bool
def StableAt (a : Word) (k : ℕ) := ∀ j, k ≤ j → a j = a k

def extend (k : ℕ) (h : Fin k → Bool) (s : Bool) : Word :=
  fun i => if hi : i < k then h ⟨i,hi⟩ else s

theorem read_prefix (k : ℕ) (h : Fin k → Bool) (s : Bool) (i : Fin k) :
    extend k h s i.val = h i := by simp [extend, i.isLt]

theorem tail (k : ℕ) (h : Fin k → Bool) (s : Bool) (i : ℕ) (hi : k ≤ i) :
    extend k h s i = s := by simp [extend, not_lt.mpr hi]

theorem stable (k : ℕ) (h : Fin k → Bool) (s : Bool) :
    StableAt (extend k h s) k := by
  intro j hj
  rw [tail k h s j hj, tail k h s k le_rfl]

theorem distinguish (k : ℕ) {h g : Fin k → Bool} {s t : Bool}
    (he : extend k h s = extend k g t) : h = g ∧ s = t := by
  constructor
  · funext i
    rw [← read_prefix k h s i, he, read_prefix]
  · rw [← tail k h s k le_rfl, he, tail k g t k le_rfl]

def nextBit (a : Word) (k : ℕ) (r : Bool) : Word :=
  fun i => if i = k then r else a i

theorem same_address (a : Word) (k : ℕ) : nextBit a k (a k) = a := by
  funext i
  simp [nextBit]
  exact fun e => congrArg a e.symm

theorem extra_address {a : Word} {k : ℕ} (h : StableAt a k)
    {r : Bool} (hr : r ≠ a k) : ¬ StableAt (nextBit a k r) k := by
  intro he
  have h1 := he (k+1) (by omega)
  simp [nextBit, h (k+1) (by omega)] at h1
  exact hr h1.symm

theorem split_defect {a b : ℝ} (ha : 0 ≤ a) (hab : a^2 + b^2 = 1) :
    (1 - a)^2 + b^2 ≤ 2 * b^2 := by
  have h : a ≤ 1 := by nlinarith [sq_nonneg b]
  nlinarith [mul_nonneg ha (sub_nonneg.mpr h)]

theorem rate_step (k : ℕ) {u v z : ℝ} (hz : 0 ≤ z)
    (hz' : z * 2^k ≤ 1/2) (hu : u ≤ 2^k)
    (hv : v ≤ (1+z)*u + z*4^k) : v ≤ 2^(k+1) := by
  have hk : (1:ℝ) ≤ 2^k := one_le_pow₀ (by norm_num)
  have h4 : (4:ℝ)^k = (2^k)^2 := by
    rw [← pow_mul, mul_comm k 2, pow_mul]; norm_num
  rw [h4] at hv
  rw [pow_succ]
  nlinarith [mul_le_mul_of_nonneg_left hu (show 0 ≤ 1+z by linarith),
    mul_le_mul_of_nonneg_right hz' (show 0 ≤ (2:ℝ)^k by positivity)]

theorem three_regions {e lo hi mid w h : ℝ} (hp : 0 < h) (h1 : h ≤ 1)
    (he : e ≤ lo + hi + mid) (hl : lo ≤ h) (hu : hi ≤ h^4)
    (hm : h^6 * mid ≤ w) (hw : w ≤ h^8) : e ≤ 3*h := by
  have hm' : mid ≤ h^2 := by
    apply le_of_mul_le_mul_left _ (show 0 < h^6 by positivity)
    rw [← pow_add]
    exact hm.trans hw
  have h2 : h^2 ≤ h := by nlinarith
  have h4 : h^4 ≤ h := by nlinarith [pow_le_pow_left₀ (sq_nonneg h) h2 2]
  linarith

/-- The per-pulse error separates the readout defect from the
    evolution and the impulse on the other Cauchy component. -/
theorem trail_limit {X : Type*} [MetricSpace X] [CompleteSpace X]
    (g fresh : ℕ → X) (err : ℕ → ℝ) {r C : ℝ}
    (hr : 0 < r) (hr' : r < 1) (hc : 0 ≤ C)
    (he : ∀ k, err k ≤ (C * r^k)^2)
    (hread : ∀ k, dist (g k) (fresh k) ^ 2 ≤ 2 * err k)
    (hrest : ∀ k, dist (fresh k) (g (k+1)) ≤ C * r^k) :
    ∃ z, Tendsto g atTop (𝓝 z) ∧ ∀ k, dist (g k) z ≤ 3*C*r^k/(1-r) := by
  have step : ∀ k, dist (g k) (g (k+1)) ≤ 3*C*r^k := by
    intro k
    have h : dist (g k) (fresh k) ≤ 2*(C*r^k) := by
      have := show 0 ≤ C*r^k by positivity
      nlinarith [he k, hread k, sq_nonneg (C*r^k)]
    linarith [hrest k, dist_triangle (g k) (fresh k) (g (k+1))]
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric r _ hr' step)
  exact ⟨z, hz, dist_le_of_le_geometric_of_tendsto r _ hr' step hz⟩

/-- A contraction that kills the current approximant sees a small tail. -/
theorem unrecorded_tail {X Y : Type*} [MetricSpace X] [NormedAddCommGroup Y]
    {g z : X} {A : X → Y} (h : ∀ x y, dist (A x) (A y) ≤ dist x y)
    (hz : A g = 0) {b : ℝ} (hb : dist g z ≤ b) : ‖A z‖ ^ 2 ≤ b ^ 2 := by
  have he := (h g z).trans hb
  rw [hz, dist_zero_left] at he
  exact pow_le_pow_left₀ (norm_nonneg _) he 2

open MeasureTheory
open scoped ENNReal

/-- A summable bound on successive disagreements forces an actual
    constant tail almost surely for any law on infinite records. -/
theorem stable_history {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (a : Ω → Word) (h : (∑' k : ℕ, μ {ω | a ω (k+1) ≠ a ω k}) ≠ ⊤) :
    ∀ᵐ ω ∂μ, ∃ k, StableAt (a ω) k := by
  filter_upwards [ae_eventually_notMem (μ := μ)
    (s := fun k => {ω | a ω (k+1) ≠ a ω k}) h] with ω hw
  obtain ⟨k, hk⟩ := eventually_atTop.1 hw
  refine ⟨k, ?_⟩
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => rfl
  | succ j hj ih =>
    have he : a ω (j+1) = a ω j := by simpa using hk j hj
    exact he.trans ih

end
end ClockTrail

#print axioms ClockTrail.read_prefix
#print axioms ClockTrail.tail
#print axioms ClockTrail.stable
#print axioms ClockTrail.distinguish
#print axioms ClockTrail.same_address
#print axioms ClockTrail.extra_address
#print axioms ClockTrail.split_defect
#print axioms ClockTrail.rate_step
#print axioms ClockTrail.three_regions
#print axioms ClockTrail.trail_limit
#print axioms ClockTrail.unrecorded_tail
#print axioms ClockTrail.stable_history
