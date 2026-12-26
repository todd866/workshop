import Mathlib

/-!
# A few modes saturate, and the rest goes to all the others

The whole has a mode for every prime. At the inverse temperature `β` the mode of `p` has the mean energy `log p / (p^β - 1)`, by Planck's formula.
The sum over the primes converges for `β > 1` and not at `β = 1`, which is the fold. Here `β` says how the weights fall from prime to prime, as
`p^(-β)`. It is a number about the whole, and needs no clock.
* `modeEnergy_lt`: however near the fold, one mode has less than `log p / (p - 1)`. So any finite group of modes **saturates**: it is pinned.
* `passes_every_bound`: near enough to the fold, the modes together have more than any amount we name.
* `fraction_vanishes`: so the fraction in any finite group of modes goes to zero. Whatever more is put in goes to **all the others**.

**The reading.** Space and time are what we see of the whole through few modes. Force enough together, and those modes can take no more. The rest
goes out into every other mode. A clock made of the pinned modes has less and less part in what is there, and from outside that looks like time
slowing down.

**What is taken.** The form of the weights, which is that of the known prime gas (Julia 1990).

**What is not shown.** That space and time come from this fold. They may well come from a later one, and then a black hole undoes that one and
leaves the primes. The primes are here as a worked case of pinning. Which modes make space and time, or that they are a finite group. That matter
forced together moves towards the fold. That the fraction of a clock is the rate at which it runs near a horizon. Nothing here is about curved
space.
-/

open Filter Topology

namespace DimensionalUnification.Hangs.ModeSaturation

/-- The mean energy of the mode of the prime `p` at `β`: Planck's formula. -/
noncomputable def modeEnergy (p : Nat.Primes) (β : ℝ) : ℝ := Real.log p / ((p : ℝ) ^ β - 1)

/-- The most that the mode of `p` can have, at the fold. -/
noncomputable def maxModeEnergy (p : Nat.Primes) : ℝ := Real.log p / ((p : ℝ) - 1)

theorem one_lt (p : Nat.Primes) : (1 : ℝ) < p := by exact_mod_cast p.2.one_lt

theorem maxModeEnergy_pos (p : Nat.Primes) : 0 < maxModeEnergy p :=
  div_pos (Real.log_pos (one_lt p)) (sub_pos.2 (one_lt p))

theorem modeEnergy_pos (p : Nat.Primes) {β : ℝ} (hβ : 1 < β) : 0 < modeEnergy p β :=
  div_pos (Real.log_pos (one_lt p)) (sub_pos.2 (Real.one_lt_rpow (one_lt p) (by linarith)))

/-- **One mode saturates.** However near the fold, it has less than a fixed amount. -/
theorem modeEnergy_lt (p : Nat.Primes) {β : ℝ} (hβ : 1 < β) : modeEnergy p β < maxModeEnergy p := by
  have h : (p : ℝ) < (p : ℝ) ^ β := by
    simpa using Real.rpow_lt_rpow_of_exponent_lt (one_lt p) hβ
  exact div_lt_div_of_pos_left (Real.log_pos (one_lt p)) (sub_pos.2 (one_lt p)) (by linarith)

/-- At the fold itself each mode comes up to its most. -/
theorem modeEnergy_tendsto (p : Nat.Primes) : Tendsto (modeEnergy p) (𝓝[>] 1) (𝓝 (maxModeEnergy p)) := by
  have hp : (0 : ℝ) < p := by linarith [one_lt p]
  have h0 : (p : ℝ) ^ (1 : ℝ) - 1 ≠ 0 := by
    rw [Real.rpow_one]
    exact (sub_pos.2 (one_lt p)).ne'
  have hc : ContinuousAt (fun β : ℝ => (p : ℝ) ^ β - 1) 1 :=
    (Real.continuousAt_const_rpow hp.ne').sub continuousAt_const
  have h : ContinuousAt (modeEnergy p) 1 := ContinuousAt.div continuousAt_const hc h0
  have := h.tendsto
  rw [show modeEnergy p 1 = maxModeEnergy p by simp [modeEnergy, maxModeEnergy]] at this
  exact this.mono_left nhdsWithin_le_nhds

/-- There is no limit to what enough modes can have between them. -/
theorem maxModeEnergy_unbounded (E : ℝ) : ∃ t : Finset Nat.Primes, E < ∑ p ∈ t, maxModeEnergy p := by
  by_contra! h
  refine Nat.Primes.not_summable_one_div (Summable.of_nonneg_of_le (fun p => by positivity) (fun p => ?_)
    (summable_of_sum_le (fun p => (maxModeEnergy_pos p).le) h))
  have hp := one_lt p
  have h1 : 1 - (p : ℝ)⁻¹ ≤ Real.log p := Real.one_sub_inv_le_log_of_pos (by linarith)
  rw [maxModeEnergy, le_div_iff₀ (by linarith)]
  calc 1 / (p : ℝ) * (p - 1) = 1 - (p : ℝ)⁻¹ := by field_simp
    _ ≤ _ := h1

/-- **The whole does not saturate.** Near enough to the fold, the modes together have more than any amount we name. -/
theorem passes_every_bound (E : ℝ) :
    ∃ t : Finset Nat.Primes, ∀ᶠ β in 𝓝[>] (1 : ℝ), E < ∑ p ∈ t, modeEnergy p β := by
  obtain ⟨t, ht⟩ := maxModeEnergy_unbounded E
  exact ⟨t, (tendsto_finsetSum t fun p _ => modeEnergy_tendsto p).eventually (lt_mem_nhds ht)⟩

/-- **The rest goes to all the others.** Take any finite group `s` of modes and any `ε`. Near enough to the fold there are other modes, none of them
in `s`, with so much energy that `s` has less than the fraction `ε` of it. -/
theorem fraction_vanishes (s : Finset Nat.Primes) {ε : ℝ} (hε : 0 < ε) :
    ∃ t : Finset Nat.Primes, Disjoint s t ∧
      ∀ᶠ β in 𝓝[>] (1 : ℝ), ∑ p ∈ s, modeEnergy p β < ε * ∑ p ∈ t, modeEnergy p β := by
  classical
  obtain ⟨t, ht⟩ := passes_every_bound ((∑ p ∈ s, maxModeEnergy p) / ε + ∑ p ∈ s, maxModeEnergy p)
  refine ⟨t \ s, Finset.disjoint_sdiff, ?_⟩
  filter_upwards [ht, self_mem_nhdsWithin] with β hβ h1
  have h1 : 1 < β := h1
  have hs : ∑ p ∈ s, modeEnergy p β ≤ ∑ p ∈ s, maxModeEnergy p := Finset.sum_le_sum fun p _ => (modeEnergy_lt p h1).le
  have hsplit : ∑ p ∈ t, modeEnergy p β ≤ ∑ p ∈ t \ s, modeEnergy p β + ∑ p ∈ s, modeEnergy p β := by
    rw [← Finset.sum_union Finset.sdiff_disjoint]
    exact Finset.sum_le_sum_of_subset_of_nonneg (by intro p hp; by_cases h : p ∈ s <;> simp [hp, h])
      fun p _ _ => (modeEnergy_pos p h1).le
  have h2 : (∑ p ∈ s, maxModeEnergy p) / ε < ∑ p ∈ t \ s, modeEnergy p β := by linarith
  rw [div_lt_iff₀ hε] at h2
  linarith

end DimensionalUnification.Hangs.ModeSaturation
