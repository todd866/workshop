import Mathlib

/-!
# A few modes are pinned, and the rest goes to all the others

The whole has a mode for every prime. When the shares fall off as `p^(-β)`, the mode of `p` holds the energy `log p / (p^β - 1)`.
The primes stand apart for `β > 1` and not at `β = 1`, which is the fold. Here `β` says how the shares fall from prime to prime.
It is a number about the whole, and needs no clock.

* `held_lt`: however near the fold, one mode holds less than `log p / (p - 1)`. So any finite group of modes is **pinned**.
* `passes_every_bound`: near enough to the fold, the modes together hold more than any amount we name.
* `share_vanishes`: so the share of any finite group of modes goes to nothing. Whatever more is put in goes to **all the others**.

**The reading.** Space and time are what we see of the whole through few modes. Force enough together, and those modes can take no more.
The rest goes out into every other mode. A clock made of the pinned modes has less and less part in what is there, and from outside
that looks like time slowing down.

**What is taken.** The form of the shares, which is that of the known prime gas.

**What is not shown.** That space and time come from this fold. They may well come from a later one, and then a black hole undoes that one
and leaves the primes. The primes are here as a worked case of pinning. Which modes make space and time, or that they are a finite group.
That matter forced together moves towards the fold. That the share of a clock is the rate at which it runs near a horizon. Nothing here is about curved space.
-/

open Filter Topology

namespace DimensionalUnification.Hangs.Spill

/-- The energy that the mode of the prime `p` holds, when the shares fall off as `p^(-β)`. -/
noncomputable def held (p : Nat.Primes) (β : ℝ) : ℝ := Real.log p / ((p : ℝ) ^ β - 1)

/-- The most that the mode of `p` can hold. -/
noncomputable def most (p : Nat.Primes) : ℝ := Real.log p / ((p : ℝ) - 1)

theorem one_lt (p : Nat.Primes) : (1 : ℝ) < p := by exact_mod_cast p.2.one_lt

theorem most_pos (p : Nat.Primes) : 0 < most p :=
  div_pos (Real.log_pos (one_lt p)) (sub_pos.2 (one_lt p))

theorem held_pos (p : Nat.Primes) {β : ℝ} (hβ : 1 < β) : 0 < held p β :=
  div_pos (Real.log_pos (one_lt p)) (sub_pos.2 (Real.one_lt_rpow (one_lt p) (by linarith)))

/-- **One mode is pinned.** However near the fold, it holds less than a fixed amount. -/
theorem held_lt (p : Nat.Primes) {β : ℝ} (hβ : 1 < β) : held p β < most p := by
  have h : (p : ℝ) < (p : ℝ) ^ β := by
    simpa using Real.rpow_lt_rpow_of_exponent_lt (one_lt p) hβ
  exact div_lt_div_of_pos_left (Real.log_pos (one_lt p)) (sub_pos.2 (one_lt p)) (by linarith)

/-- At the fold itself each mode comes up to the most it can hold. -/
theorem held_tendsto (p : Nat.Primes) : Tendsto (held p) (𝓝[>] 1) (𝓝 (most p)) := by
  have hp : (0 : ℝ) < p := by linarith [one_lt p]
  have h0 : (p : ℝ) ^ (1 : ℝ) - 1 ≠ 0 := by
    rw [Real.rpow_one]
    exact (sub_pos.2 (one_lt p)).ne'
  have hc : ContinuousAt (fun β : ℝ => (p : ℝ) ^ β - 1) 1 :=
    (Real.continuousAt_const_rpow hp.ne').sub continuousAt_const
  have h : ContinuousAt (held p) 1 := ContinuousAt.div continuousAt_const hc h0
  have := h.tendsto
  rw [show held p 1 = most p by simp [held, most]] at this
  exact this.mono_left nhdsWithin_le_nhds

/-- There is no limit to what enough modes can hold between them. -/
theorem most_unbounded (E : ℝ) : ∃ t : Finset Nat.Primes, E < ∑ p ∈ t, most p := by
  by_contra! h
  refine Nat.Primes.not_summable_one_div (Summable.of_nonneg_of_le (fun p => by positivity) (fun p => ?_)
    (summable_of_sum_le (fun p => (most_pos p).le) h))
  have hp := one_lt p
  have h1 : 1 - (p : ℝ)⁻¹ ≤ Real.log p := Real.one_sub_inv_le_log_of_pos (by linarith)
  rw [most, le_div_iff₀ (by linarith)]
  calc 1 / (p : ℝ) * (p - 1) = 1 - (p : ℝ)⁻¹ := by field_simp
    _ ≤ _ := h1

/-- **The whole is not pinned.** Near enough to the fold, the modes together hold more than any amount we name. -/
theorem passes_every_bound (E : ℝ) :
    ∃ t : Finset Nat.Primes, ∀ᶠ β in 𝓝[>] (1 : ℝ), E < ∑ p ∈ t, held p β := by
  obtain ⟨t, ht⟩ := most_unbounded E
  exact ⟨t, (tendsto_finsetSum t fun p _ => held_tendsto p).eventually (lt_mem_nhds ht)⟩

/-- **The rest goes to all the others.** Take any finite group `s` of modes and any share `ε`. Near enough to the fold there are other
modes, none of them in `s`, that hold so much that `s` has less than the share `ε` of it. -/
theorem share_vanishes (s : Finset Nat.Primes) {ε : ℝ} (hε : 0 < ε) :
    ∃ t : Finset Nat.Primes, Disjoint s t ∧
      ∀ᶠ β in 𝓝[>] (1 : ℝ), ∑ p ∈ s, held p β < ε * ∑ p ∈ t, held p β := by
  classical
  obtain ⟨t, ht⟩ := passes_every_bound ((∑ p ∈ s, most p) / ε + ∑ p ∈ s, most p)
  refine ⟨t \ s, Finset.disjoint_sdiff, ?_⟩
  filter_upwards [ht, self_mem_nhdsWithin] with β hβ h1
  have h1 : 1 < β := h1
  have hs : ∑ p ∈ s, held p β ≤ ∑ p ∈ s, most p := Finset.sum_le_sum fun p _ => (held_lt p h1).le
  have hsplit : ∑ p ∈ t, held p β ≤ ∑ p ∈ t \ s, held p β + ∑ p ∈ s, held p β := by
    rw [← Finset.sum_union Finset.sdiff_disjoint]
    exact Finset.sum_le_sum_of_subset_of_nonneg (by intro p hp; by_cases h : p ∈ s <;> simp [hp, h])
      fun p _ _ => (held_pos p h1).le
  have h2 : (∑ p ∈ s, most p) / ε < ∑ p ∈ t \ s, held p β := by linarith
  rw [div_lt_iff₀ hε] at h2
  linarith

end DimensionalUnification.Hangs.Spill
