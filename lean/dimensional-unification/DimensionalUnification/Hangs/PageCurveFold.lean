import DimensionalUnification.Hangs.QuantumSecondLaw

/-!
# Black-hole Page curve as a finite-horizon dimensional fold

Formalises the exact bipartite entanglement ceiling of a finite `N`-qubit black-hole/radiation
system and contrasts it with the monotonic thermal Hawking shadow:

1. **Symmetry and return to zero (`page_curve_symmetric_and_returns_zero`):**
   `pageCeiling N k = min k (N - k) * log 2` satisfies `pageCeiling N k = pageCeiling N (N - k)`
   for every `k ≤ N`, and vanishes at `k = 0` and `k = N`.
2. **Midpoint peak (`page_curve_peaks_at_midpoint`):**
   for all `k ≤ N`, `pageCeiling N k ≤ pageCeiling N (N / 2)`; for even `N = 2 * m`, the peak is
   strictly unique at `k = m`.
3. **Hawking shadow violates unitarity after Page time
   (`hawking_shadow_violates_unitarity_after_page_time`):**
   for every `N / 2 < k ≤ N`, the naive thermal line `hawkingThermal k = k * log 2` strictly
   exceeds the unitary ceiling `pageCeiling N k` by `(2 * k - N) * log 2`.
4. **Page turn equals half the horizon room (`page_turn_equals_half_horizon_room`):**
   at `N = 2 * m` (`m > 0`), `pageCeiling (2 * m) m = hawkingThermal (2 * m) / 2`.
5. **Bipartite information recovery after Page time
   (`bipartite_information_recovery_after_page_time`):**
   the accessible radiation information `radInfo N k = hawkingThermal k - pageCeiling N k` is
   identically zero up to Page time (`2 * k ≤ N`) and strictly positive, growing linearly as
   `(2 * k - N) * log 2`, after Page time (`N < 2 * k`).

**What is taken.** Idealised unitary tent ceiling `min k (N - k) * log 2` for an `N`-qubit pure
state bipartition (exact Haar-random finite-size `N = 10` Page corrections are verified numerically
in `rust/non3d-physics/src/page_curve.rs`).

**What is not shown.** Microscopic evaporation dynamics or dynamical island geometry in `3+1`D.
-/

namespace DimensionalUnification.Hangs.PageCurveFold

noncomputable section

/-- Unitary entanglement-entropy ceiling (in nats) of a `k`-qubit radiation subsystem in an
`N`-qubit pure state. -/
def pageCeiling (N k : ℕ) : ℝ := ((min k (N - k) : ℕ) : ℝ) * Real.log 2

/-- Naive monotonic thermal Hawking entropy (in nats) ignoring global purity of the fold. -/
def hawkingThermal (k : ℕ) : ℝ := (k : ℝ) * Real.log 2

/-- Accessible quantum information in radiation relative to the thermal shadow. -/
def radInfo (N k : ℕ) : ℝ := hawkingThermal k - pageCeiling N k

private lemma log_two_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

/-- **The Page curve is symmetric under bipartition swap and returns to zero at full evaporation.** -/
theorem page_curve_symmetric_and_returns_zero {N : ℕ} :
    (∀ k : ℕ, k ≤ N → pageCeiling N k = pageCeiling N (N - k)) ∧
    pageCeiling N 0 = 0 ∧ pageCeiling N N = 0 := by
  refine ⟨?_, by simp [pageCeiling], by simp [pageCeiling]⟩
  intro k hk
  unfold pageCeiling
  have hsub : N - (N - k) = k := by omega
  rw [hsub, min_comm]

/-- **The Page curve peaks at the midpoint `k = N / 2`, uniquely when `N` is even.** -/
theorem page_curve_peaks_at_midpoint {N : ℕ} :
    (∀ k : ℕ, k ≤ N → pageCeiling N k ≤ pageCeiling N (N / 2)) ∧
    (∀ m k : ℕ, k ≤ 2 * m → k ≠ m → pageCeiling (2 * m) k < pageCeiling (2 * m) m) := by
  have hlog : 0 < Real.log 2 := log_two_pos
  constructor
  · intro k hk
    unfold pageCeiling
    have hmin_le : min k (N - k) ≤ min (N / 2) (N - N / 2) := by omega
    have hcast : ((min k (N - k) : ℕ) : ℝ) ≤ ((min (N / 2) (N - N / 2) : ℕ) : ℝ) := by
      exact_mod_cast hmin_le
    exact mul_le_mul_of_nonneg_right hcast hlog.le
  · intro m k hk hne
    unfold pageCeiling
    have hlt : min k (2 * m - k) < min m (2 * m - m) := by omega
    have hcast : ((min k (2 * m - k) : ℕ) : ℝ) < ((min m (2 * m - m) : ℕ) : ℝ) := by
      exact_mod_cast hlt
    exact mul_lt_mul_of_pos_right hcast hlog

/-- **The thermal Hawking shadow strictly exceeds the unitary ceiling after Page time.** -/
theorem hawking_shadow_violates_unitarity_after_page_time {N k : ℕ}
    (hafter : N / 2 < k) (hle : k ≤ N) :
    pageCeiling N k < hawkingThermal k ∧
    hawkingThermal k - pageCeiling N k = ((2 * k - N : ℕ) : ℝ) * Real.log 2 := by
  have hlog : 0 < Real.log 2 := log_two_pos
  have hmin_eq : min k (N - k) = N - k := by omega
  have hlt_nat : N - k < k := by omega
  have hdiff_nat : k - (N - k) = 2 * k - N := by omega
  unfold pageCeiling hawkingThermal
  rw [hmin_eq]
  constructor
  · have hcast : ((N - k : ℕ) : ℝ) < (k : ℝ) := by exact_mod_cast hlt_nat
    exact mul_lt_mul_of_pos_right hcast hlog
  · have hcast_sub : (k : ℝ) - ((N - k : ℕ) : ℝ) = ((2 * k - N : ℕ) : ℝ) := by
      have : (k : ℝ) - ((N - k : ℕ) : ℝ) = ((k - (N - k) : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega : N - k ≤ k)]
      rw [this, hdiff_nat]
    rw [← sub_mul, hcast_sub]

/-- **Page turn occurs at exactly half of the total horizon entropy room.** -/
theorem page_turn_equals_half_horizon_room {m : ℕ} (_hm : 0 < m) :
    pageCeiling (2 * m) m = hawkingThermal (2 * m) / 2 := by
  unfold pageCeiling hawkingThermal
  have hmin : min m (2 * m - m) = m := by omega
  rw [hmin, Nat.cast_mul, Nat.cast_ofNat]
  ring

/-- **Accessible radiation information stays zero until Page time and recovers linearly after.** -/
theorem bipartite_information_recovery_after_page_time {N k : ℕ} (hle : k ≤ N) :
    (2 * k ≤ N → radInfo N k = 0) ∧
    (N < 2 * k → radInfo N k = ((2 * k - N : ℕ) : ℝ) * Real.log 2 ∧ 0 < radInfo N k) := by
  have hlog : 0 < Real.log 2 := log_two_pos
  constructor
  · intro hbefore
    unfold radInfo hawkingThermal pageCeiling
    have hmin : min k (N - k) = k := by omega
    rw [hmin, sub_self]
  · intro hafter
    have hgt : N / 2 < k := by omega
    have hviol := hawking_shadow_violates_unitarity_after_page_time hgt hle
    unfold radInfo
    refine ⟨hviol.2, ?_⟩
    rw [hviol.2]
    have hpos_nat : 0 < 2 * k - N := by omega
    exact mul_pos (Nat.cast_pos.mpr hpos_nat) hlog

end

end DimensionalUnification.Hangs.PageCurveFold

#print axioms DimensionalUnification.Hangs.PageCurveFold.page_curve_symmetric_and_returns_zero
#print axioms DimensionalUnification.Hangs.PageCurveFold.page_curve_peaks_at_midpoint
#print axioms DimensionalUnification.Hangs.PageCurveFold.hawking_shadow_violates_unitarity_after_page_time
#print axioms DimensionalUnification.Hangs.PageCurveFold.page_turn_equals_half_horizon_room
#print axioms DimensionalUnification.Hangs.PageCurveFold.bipartite_information_recovery_after_page_time
