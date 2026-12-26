import DimensionalUnification.Hangs.Hysteresis
import DimensionalUnification.Hangs.SecondLaw

/-!
# Reversible cycles and the upkeep of a low-dimensional anchor (Premise 32)

Premise 32 (author, 20 December 2026): "Yeah, so essentially what you're modeling is the cycle of
how a pattern can zoom around in circles in a reversible substrate without getting erased. But it
needs to have some constant intake of energy to keep resetting its low dimensional anchor. So the
thermodynamics of intelligence."

This file joins `Hysteresis` (lock drift on the prime whole) with `SecondLaw` (finite-bath
reversible exchanges):

* `reversible_cycle_lossless`: moving through the whole with `θ ↦ flow t + L.act θ` is bijective
  and preserves Haar measure — nothing is erased inside the reversible substrate.
* `anchor_exits_window`: because no combination of prime logarithms vanishes (`frequency_ne_zero`),
  every locked low-dimensional anchor exits any proper window `w < π` past every evolution label `a`
  (`L.not_for_good`).
* `anchor_relock_rate_lower_bound`: for any lock `against A B ≠ 0` bounded by integer size `N`,
  the minimum drift-induced re-lock rate `|frequency (against A B)| / w` is strictly bounded below
  by `1 / (N * w)` (`Hysteresis.drift_lower_bound`).
* `more_modes_lower_upkeep_rate`: spreading the anchor across `n` prime modes lowers the required
  re-lock rate exponentially via `Hysteresis.slow_lock`: at most `(totalFrequency V / w) / (2^n - 1)`.
* `cycle_reset_heat_strictly_positive`: sustaining an anchor across `R ≥ 1` finite-bath reset
  exchanges, each removing at least `ΔH > 0` entropy, dissipates strictly more than `R * k_B T * ΔH`
  heat (`SecondLaw.ReversibleExchange.second_law_strict`), and no finite-bath reset blanks an
  uncertain anchor exactly (`SecondLaw.ReversibleExchange.final_ne_pointMass`).

**What is taken.** Finite-bath reversible exchange semantics (`SecondLaw.ReversibleExchange`) and
that holding an anchor within phase window `w` requires resetting it once drift exits `w`.

**What is not shown.** The continuous-time master equation linking evolution label `t` to a
specific external laboratory clock, or the exact feedback controller that triggers each re-lock.
-/

namespace DimensionalUnification.Hangs.ReversibleCycleUpkeep

open MeasureTheory
open DimensionalUnification.Whole DimensionalUnification.Hysteresis
open DimensionalUnification.S0 DimensionalUnification.S3 DimensionalUnification.SecondLaw

noncomputable section

/-- **Reversible cycling loses nothing.** Combining a lock `L` with any evolution step `flow t`
is bijective and preserves Haar measure on the prime whole. -/
theorem reversible_cycle_lossless (L : Lock) (t : ℝ) :
    Function.Bijective (fun θ : State => flow t + L.act θ) ∧
    MeasurePreserving (fun θ : State => flow t + L.act θ) haar haar := by
  have htrans : MeasurePreserving (flow t + ·) haar haar := measurePreserving_add_left haar (flow t)
  have hbij_trans : Function.Bijective (flow t + ·) :=
    (Equiv.addLeft (flow t)).bijective
  exact ⟨hbij_trans.comp (Function.Involutive.bijective L.act_act), htrans.comp L.measurePreserving_act⟩

/-- **Every low-dimensional anchor eventually drifts out of any proper window `w < π`.** Past any
evolution label `a`, there is a later label `t > a` at which the locked relation leaves `w`. -/
theorem anchor_exits_window (L : Lock) {w : ℝ} (hw : w < Real.pi) (a : ℝ) (θ : State) :
    ∃ t > a, w < ‖relPhase (flow t + L.act θ) L.k - θ L.r‖ := by
  obtain ⟨t, ht, heq⟩ := L.not_for_good a θ
  exact ⟨t, ht, by rw [heq]; exact hw⟩

/-- **Strictly positive minimum re-lock rate.** For a relation `against A B ≠ 0` with factor
products at most `N > 0` and phase tolerance `w > 0`, the drift-induced re-lock rate
`|frequency (against A B)| / w` is at least `1 / (N * w)`. -/
theorem anchor_relock_rate_lower_bound {A B : Finset Nat.Primes} {N : ℕ} (hN : 0 < N)
    {w : ℝ} (hw : 0 < w)
    (hA : ∏ p ∈ A, p.val ≤ N) (hB : ∏ p ∈ B, p.val ≤ N) (h : against A B ≠ 0) :
    0 < 1 / ((N : ℝ) * w) ∧
    1 / ((N : ℝ) * w) ≤ |frequency (against A B)| / w := by
  have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hlb := drift_lower_bound hA hB h
  have hpos : 0 < 1 / ((N : ℝ) * w) := by positivity
  refine ⟨hpos, ?_⟩
  have h1 : 1 / (N : ℝ) ≤ |frequency (against A B)| := by
    rw [div_le_iff₀ hNR]
    exact hlb
  have h2 := div_le_div_of_nonneg_right h1 hw.le
  rw [div_div] at h2
  exact h2

/-- **Higher reversible dimensionality lowers upkeep rate exponentially.** On any nonempty finite
set `V` of `n` prime modes with a fresh storage mode `r ∉ V`, there exists a lock `L` on `V`
whose re-lock rate `|frequency L.k| / w` is at most `(totalFrequency V / w) / (2 ^ V.card - 1)`. -/
theorem more_modes_lower_upkeep_rate {V : Finset Nat.Primes} (hV : V.Nonempty)
    {r : Nat.Primes} (hr : r ∉ V) {w : ℝ} (hw : 0 < w) :
    ∃ L : Lock, L.r = r ∧ (∃ A ⊆ V, ∃ B ⊆ V, L.k = against A B) ∧
      |frequency L.k| / w ≤ (totalFrequency V / w) / (2 ^ V.card - 1) := by
  obtain ⟨L, hLr, hAB, hfreq⟩ := slow_lock hV hr
  refine ⟨L, hLr, hAB, ?_⟩
  have hdiv := div_le_div_of_nonneg_right hfreq hw.le
  calc
    |frequency L.k| / w ≤ (totalFrequency V / (2 ^ V.card - 1)) / w := hdiv
    _ = (totalFrequency V / w) / (2 ^ V.card - 1) := by rw [div_right_comm]

/-- **Sustained anchor resets strictly exceed the Landauer floor and cannot blank perfectly.**
Across `R ≥ 1` finite-bath reversible reset steps removing at least `ΔH > 0` entropy each, total
heat is strictly greater than `R * k_B T * ΔH`, and any uncertain anchor remains non-point-mass
after every finite-bath reset. -/
theorem cycle_reset_heat_strictly_positive
    {S B : Type*} [Fintype S] [DecidableEq S] [Fintype B] [Nonempty B]
    {bath : ThermalBath} {R : ℕ} (hR : 0 < R) {ΔH : ℝ} (hΔ : 0 < ΔH)
    (X : Fin R → ReversibleExchange S B bath)
    (hdrop : ∀ i : Fin R, ΔH ≤ shannonEntropy (X i).initial - shannonEntropy (X i).final) :
    (R : ℝ) * (bath.kT * ΔH) < ∑ i : Fin R, (X i).heat ∧
    (∀ (i : Fin R) {s₁ s₂ : S}, s₁ ≠ s₂ →
      (X i).initial.prob s₁ ≠ 0 → (X i).initial.prob s₂ ≠ 0 →
      ∀ blank : S, (X i).final ≠ ProbDist.pointMass blank) := by
  have hstrict : ∀ i : Fin R, bath.kT * ΔH < (X i).heat := by
    intro i
    have hlt : shannonEntropy (X i).final < shannonEntropy (X i).initial := by
      linarith [hdrop i]
    have h1 := (X i).second_law_strict hlt
    have h2 : bath.kT * ΔH ≤ bath.kT * (shannonEntropy (X i).initial - shannonEntropy (X i).final) :=
      mul_le_mul_of_nonneg_left (hdrop i) bath.hkT.le
    exact lt_of_le_of_lt h2 h1
  have hsum : (R : ℝ) * (bath.kT * ΔH) < ∑ i : Fin R, (X i).heat := by
    have : Nonempty (Fin R) := ⟨⟨0, hR⟩⟩
    calc
      (R : ℝ) * (bath.kT * ΔH) = ∑ _i : Fin R, bath.kT * ΔH := by simp
      _ < ∑ i : Fin R, (X i).heat :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => hstrict i
  exact ⟨hsum, fun i _ _ hne h1 h2 blank => (X i).final_ne_pointMass hne h1 h2 blank⟩

end

end DimensionalUnification.Hangs.ReversibleCycleUpkeep

#print axioms DimensionalUnification.Hangs.ReversibleCycleUpkeep.reversible_cycle_lossless
#print axioms DimensionalUnification.Hangs.ReversibleCycleUpkeep.anchor_exits_window
#print axioms DimensionalUnification.Hangs.ReversibleCycleUpkeep.anchor_relock_rate_lower_bound
#print axioms DimensionalUnification.Hangs.ReversibleCycleUpkeep.more_modes_lower_upkeep_rate
#print axioms DimensionalUnification.Hangs.ReversibleCycleUpkeep.cycle_reset_heat_strictly_positive
