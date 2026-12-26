import DimensionalUnification.Hangs.CollapsedSubstrate2D
import DimensionalUnification.Hangs.CouplingIsEnergy

/-!
# Emergent spacetime from high-dimensional oscillatory folds: off-crust dark matter

This file links the ontology in `docs/ONTOLOGY.md` and `docs/FOLDS.md` directly to the
`rust/dark-substrate` simulation suite (Experiments 6 and 7):

* **Universal coupling across crust and off-crust (`off_crust_gravitates_equally`):**
  from `CouplingIsEnergy.coupling_is_energy`, any additive non-decreasing coupling to a shared
  collective spacetime mode depends only on energy (`c * log m`), with one universal constant for
  both 3D-crust modes and off-crust modes.
* **Fold overflow exceeds any dark-to-visible ratio (`fold_overflow_exceeds_any_dark_ratio`):**
  because any nonempty finite 3D crust `s_EM` saturates strictly below `modeRoom s_EM` while the
  prime-gas whole diverges as `β → 1⁺`, disjoint off-crust modes surpass any target ratio `R`.
* **Fold-clock slowdown with cut dimension (`fold_clock_slows_with_dimension`):**
  for alignment tolerance `0 < ε < π`, the fold-registration probability bound `(ε / π)^n` drops
  strictly as the cut size `n` grows.
* **Cosmic-horizon pinning threshold (`cosmic_horizon_pinning_threshold`):**
  the Unruh–Gibbons–Hawking temperature comparison reduces cleanly to `a_H = c H / (2π) < g`,
  and an expanding Hubble rate `H₁ < H₂` strictly raises both `a_H` and the BTFR asymptotic speed
  `(G M a_H)^(1/4)`.
* **Hybrid screened excess (`hybrid_fold_screened_excess`):**
  both collisionless off-crust pocket acceleration `g_pockets > 0` and the exponentially screened
  2D-pinned flux factor `1 / (1 - exp(-√(g_N / a_H)))` strictly boost `g_N`.

**What is taken.** The classical Unruh/Gibbons–Hawking identifications, the form of the prime-gas
weights (`ModeSaturation`), and the premises of `CouplingIsEnergy` and `SaturationHorizon`.

**What is not shown.** The exact freeze-out parameter `β_freeze`, the CMB acoustic peak heights,
or why a specific finite prime subset forms the 3D electromagnetic crust.
-/

namespace DimensionalUnification.Hangs.FoldEmergentDarkMatter

open Filter Topology
open DimensionalUnification.Hangs.ModeSaturation
open DimensionalUnification.Hangs.SaturationHorizon
open DimensionalUnification.CouplingIsEnergy

noncomputable section

/-- Cosmic horizon characteristic acceleration `c H / (2π)`. -/
def horizonAccel (c H : ℝ) : ℝ := c * H / (2 * Real.pi)

/-- Unruh temperature `ħ g / (2π c k_B)` associated with proper acceleration `g`. -/
def unruhTemp (ħ kB c g : ℝ) : ℝ := ħ * g / (2 * Real.pi * c * kB)

/-- **Universal gravitational coupling across crust and off-crust.** Any additive, non-decreasing
coupling `f` to the shared collective mode equals `c * log n` with one constant `c ≥ 0` for both
3D-crust levels `m` and off-crust levels `n`. -/
theorem off_crust_gravitates_equally {f : ℕ → ℝ}
    (adds : ∀ m n, m ≠ 0 → n ≠ 0 → f (m * n) = f m + f n)
    (grows : ∀ m n, m ≠ 0 → m ≤ n → f m ≤ f n) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ m n, m ≠ 0 → n ≠ 0 →
      f m = c * Real.log m ∧ f n = c * Real.log n ∧
      f (m * n) = c * Real.log m + c * Real.log n := by
  obtain ⟨c, hc, hfn⟩ := coupling_is_energy adds grows
  refine ⟨c, hc, fun m n hm hn => ⟨hfn m hm, hfn n hn, ?_⟩⟩
  rw [adds m n hm hn, hfn m hm, hfn n hn]

/-- **Fold overflow exceeds any dark-to-visible ratio.** For any nonempty finite 3D crust `s_EM`
and any target ratio `R`, there is a disjoint finite set `t` of off-crust prime modes whose energy
ratio to `s_EM` strictly exceeds `R` sufficiently close to the fold (`β → 1⁺`). -/
theorem fold_overflow_exceeds_any_dark_ratio {s_EM : Finset Nat.Primes} (hs : s_EM.Nonempty)
    (R : ℝ) :
    ∃ t : Finset Nat.Primes, Disjoint s_EM t ∧
      ∀ᶠ β in 𝓝[>] (1 : ℝ),
        R < (∑ p ∈ t, modeEnergy p β) / (∑ p ∈ s_EM, modeEnergy p β) := by
  obtain ⟨t, hdisj, ht⟩ := overflow_into_bulk s_EM (max R 0 * modeRoom s_EM)
  refine ⟨t, hdisj, ?_⟩
  filter_upwards [ht, self_mem_nhdsWithin] with β hβ h1
  have h1' : 1 < β := h1
  have hpos_s : 0 < ∑ p ∈ s_EM, modeEnergy p β :=
    Finset.sum_pos (fun p _ => modeEnergy_pos p h1') hs
  have hlt_s : ∑ p ∈ s_EM, modeEnergy p β < modeRoom s_EM :=
    pinned_modes_strictly_below_room hs h1'
  have hR_le : R * ∑ p ∈ s_EM, modeEnergy p β ≤ max R 0 * modeRoom s_EM := by
    calc
      R * ∑ p ∈ s_EM, modeEnergy p β
        ≤ max R 0 * ∑ p ∈ s_EM, modeEnergy p β :=
          mul_le_mul_of_nonneg_right (le_max_left R 0) hpos_s.le
      _ ≤ max R 0 * modeRoom s_EM :=
          mul_le_mul_of_nonneg_left hlt_s.le (le_max_right R 0)
  rw [lt_div_iff₀ hpos_s]
  linarith

/-- **Fold-clock slowdown with cut dimension.** For any proper alignment tolerance `0 < ε < π`,
increasing the number of jointly aligned modes from `n₁` to `n₂` strictly reduces the Haar
alignment bound `(ε / π)^n`. -/
theorem fold_clock_slows_with_dimension {ε : ℝ} (hε : 0 < ε) (hlt : ε < Real.pi)
    {n₁ n₂ : ℕ} (hn : n₁ < n₂) :
    (ε / Real.pi) ^ n₂ < (ε / Real.pi) ^ n₁ := by
  have hpos : 0 < ε / Real.pi := div_pos hε Real.pi_pos
  have hone : ε / Real.pi < 1 := (div_lt_one Real.pi_pos).mpr hlt
  exact pow_lt_pow_right_of_lt_one₀ hpos hone hn

/-- **Cosmic-horizon pinning threshold and redshift scaling.** At fixed positive `ħ, k_B, c`,
the Unruh temperature at proper acceleration `g` exceeds the cosmic horizon temperature exactly
when `c H / (2π) < g`. For higher expansion rate `H₁ < H₂`, both `horizonAccel c H` and the BTFR
asymptotic speed `√(√(G M a_H))` strictly increase. -/
theorem cosmic_horizon_pinning_threshold {ħ kB c H g G M H₁ H₂ : ℝ}
    (hħ : 0 < ħ) (hkB : 0 < kB) (hc : 0 < c)
    (hG : 0 < G) (hM : 0 < M) (hH₁ : 0 < H₁) (hH12 : H₁ < H₂) :
    (unruhTemp ħ kB c (horizonAccel c H) < unruhTemp ħ kB c g ↔ horizonAccel c H < g) ∧
    horizonAccel c H₁ < horizonAccel c H₂ ∧
    Real.sqrt (Real.sqrt (G * M * horizonAccel c H₁)) <
      Real.sqrt (Real.sqrt (G * M * horizonAccel c H₂)) := by
  have hdenom : 0 < 2 * Real.pi * c * kB := by positivity
  have hiff : unruhTemp ħ kB c (horizonAccel c H) < unruhTemp ħ kB c g ↔ horizonAccel c H < g := by
    unfold unruhTemp
    rw [div_lt_div_iff_of_pos_right hdenom]
    exact mul_lt_mul_iff_right₀ hħ
  have ha1 : 0 < horizonAccel c H₁ := by unfold horizonAccel; positivity
  have ha12 : horizonAccel c H₁ < horizonAccel c H₂ := by
    unfold horizonAccel
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hH12 hc) (by positivity)
  have hprod_pos : 0 ≤ G * M * horizonAccel c H₁ := by positivity
  have hprod_lt : G * M * horizonAccel c H₁ < G * M * horizonAccel c H₂ :=
    mul_lt_mul_of_pos_left ha12 (mul_pos hG hM)
  have hsqrt1 : Real.sqrt (G * M * horizonAccel c H₁) < Real.sqrt (G * M * horizonAccel c H₂) :=
    Real.sqrt_lt_sqrt hprod_pos hprod_lt
  have hsqrt2 :
      Real.sqrt (Real.sqrt (G * M * horizonAccel c H₁)) <
        Real.sqrt (Real.sqrt (G * M * horizonAccel c H₂)) :=
    Real.sqrt_lt_sqrt (Real.sqrt_nonneg _) hsqrt1
  exact ⟨hiff, ha12, hsqrt2⟩

/-- **Hybrid screened excess.** Both collisionless off-crust pocket acceleration `g_pockets > 0`
and the exponentially screened 2D-pinned flux transition strictly exceed the bare Newtonian
crust acceleration `g_N > 0`. -/
theorem hybrid_fold_screened_excess {g_N a_H g_pockets : ℝ}
    (hg : 0 < g_N) (ha : 0 < a_H) (hp : 0 < g_pockets) :
    g_N < g_N + g_pockets ∧
    1 < 1 / (1 - Real.exp (-Real.sqrt (g_N / a_H))) ∧
    g_N < g_N / (1 - Real.exp (-Real.sqrt (g_N / a_H))) := by
  have hrt : 0 < Real.sqrt (g_N / a_H) := Real.sqrt_pos.mpr (div_pos hg ha)
  have hexp_pos : 0 < Real.exp (-Real.sqrt (g_N / a_H)) := Real.exp_pos _
  have hexp_lt : Real.exp (-Real.sqrt (g_N / a_H)) < 1 := by
    rw [Real.exp_lt_one_iff]
    linarith
  have hden_pos : 0 < 1 - Real.exp (-Real.sqrt (g_N / a_H)) := by linarith
  have hden_lt : 1 - Real.exp (-Real.sqrt (g_N / a_H)) < 1 := by linarith
  refine ⟨by linarith, ?_, ?_⟩
  · exact (lt_div_iff₀ hden_pos).mpr (by linarith)
  · exact (lt_div_iff₀ hden_pos).mpr (by nlinarith)

end

end DimensionalUnification.Hangs.FoldEmergentDarkMatter

#print axioms DimensionalUnification.Hangs.FoldEmergentDarkMatter.off_crust_gravitates_equally
#print axioms DimensionalUnification.Hangs.FoldEmergentDarkMatter.fold_overflow_exceeds_any_dark_ratio
#print axioms DimensionalUnification.Hangs.FoldEmergentDarkMatter.fold_clock_slows_with_dimension
#print axioms DimensionalUnification.Hangs.FoldEmergentDarkMatter.cosmic_horizon_pinning_threshold
#print axioms DimensionalUnification.Hangs.FoldEmergentDarkMatter.hybrid_fold_screened_excess
