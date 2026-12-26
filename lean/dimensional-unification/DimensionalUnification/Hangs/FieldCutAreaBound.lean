import DimensionalUnification.Hangs.AnchorMetricGravitySeam

/-!
# Field-cut entanglement entropy and the area-law vacuum minimum

Advances Roadmap Win #1 (`Cut`): derives the monotonicity of single-mode bosonic entanglement
entropy, the boundary-cut area lower bound, positivity of finite relative entropy, and the
consequence that the vacuum minimizes the room `cap - S` left under an area entropy cap
(Jacobson's maximal vacuum entanglement condition).

1. **Bosonic mode entropy (`bosonic_mode_entropy_nonneg_and_strict_mono`):**
   `bosonicEntropy n = (n + 1) * log (n + 1) - n * log n` vanishes at `n = 0`, is nonnegative
   on `[0, ∞)`, and is strictly increasing on `[0, ∞)`.
2. **Boundary-cut area lower bound (`boundary_cut_area_lower_bound`):**
   for any finite boundary index set `B` with mode occupations `n b ≥ n_min ≥ 0`, the total
   entropy is bounded below by `|B| * bosonicEntropy n_min`.
3. **Relative entropy positivity (`relative_entropy_nonneg`):**
   for any strictly positive finite probability distributions `p, q`, the Kullback-Leibler
   divergence `∑ i, p i * log (p i / q i)` is nonnegative.
4. **Vacuum minimizes room under an area cap (`vacuum_minimizes_room_under_area_cap`):**
   under the modular energy-area balance `cap - cap_vac = deltaK` and `deltaK - (S - S_vac) = relEnt`,
   nonnegativity of `relEnt` implies `cap_vac - S_vac ≤ cap - S` (strict when `relEnt > 0`).
5. **Unruh modular area bridge (`unruh_modular_area_bridge`):**
   for acceleration `a > 0` and energy increment `dE > 0`, the modular heat term
   `(2 * π / a) * dE` is strictly positive, strictly increasing in `dE`, and strictly decreasing
   in `a`.

**What is taken.** Finite-mode bosonic occupation entropy formula and modular energy-area
balance relation.

**What is not shown.** Continuum algebraic QFT (Type III₁ von Neumann factor) cutoff limit.
-/

namespace DimensionalUnification.Hangs.FieldCutAreaBound

noncomputable section

/-- Single-mode bosonic entanglement entropy as a function of mean occupation `n ≥ 0`. -/
def bosonicEntropy (n : ℝ) : ℝ := (n + 1) * Real.log (n + 1) - n * Real.log n

/-- Remaining entropy room left below a horizon area cap `cap`. -/
def room (cap S : ℝ) : ℝ := cap - S

/-- **Single-mode bosonic entropy vanishes at zero, is nonnegative, and strictly increases.** -/
theorem bosonic_mode_entropy_nonneg_and_strict_mono :
    bosonicEntropy 0 = 0 ∧
    (∀ n : ℝ, 0 ≤ n → 0 ≤ bosonicEntropy n) ∧
    StrictMonoOn bosonicEntropy (Set.Ici 0) := by
  have hzero : bosonicEntropy 0 = 0 := by simp [bosonicEntropy]
  have hcont : ContinuousOn bosonicEntropy (Set.Ici 0) := by
    unfold bosonicEntropy
    refine Continuous.continuousOn ?_
    exact (Real.continuous_mul_log.comp (continuous_id.add continuous_const)).sub
      Real.continuous_mul_log
  have hderiv : ∀ x : ℝ, 0 < x →
      HasDerivAt bosonicEntropy (Real.log (x + 1) - Real.log x) x := by
    intro x hx
    unfold bosonicEntropy
    have h1 : HasDerivAt (fun t : ℝ => t + 1) 1 x := (hasDerivAt_id x).add_const 1
    have hxp : x + 1 ≠ 0 := by linarith
    have hd1 : HasDerivAt (fun t : ℝ => (t + 1) * Real.log (t + 1))
        (1 * Real.log (x + 1) + (x + 1) * (1 / (x + 1))) x := by
      exact h1.mul (h1.log hxp)
    have hd2 : HasDerivAt (fun t : ℝ => t * Real.log t)
        (1 * Real.log x + x * x⁻¹) x := by
      exact (hasDerivAt_id x).mul (Real.hasDerivAt_log hx.ne')
    have hsub := hd1.sub hd2
    have hEq : (1 * Real.log (x + 1) + (x + 1) * (1 / (x + 1))) -
        (1 * Real.log x + x * x⁻¹) = Real.log (x + 1) - Real.log x := by
      field_simp [hxp, hx.ne']
      ring
    exact hsub.congr_deriv hEq
  have hmono : StrictMonoOn bosonicEntropy (Set.Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) hcont ?_
    intro x hx
    rw [interior_Ici] at hx
    rw [(hderiv x hx).deriv]
    exact sub_pos.mpr (Real.log_lt_log hx (by linarith))
  refine ⟨hzero, ?_, hmono⟩
  intro n hn
  rw [← hzero]
  exact hmono.monotoneOn (Set.mem_Ici.mpr le_rfl) hn hn

/-- **Boundary-cut entropy is bounded below by boundary cardinality times minimum mode entropy.** -/
theorem boundary_cut_area_lower_bound {B : Type*} [Fintype B]
    (n : B → ℝ) {n_min : ℝ} (hmin : 0 ≤ n_min) (hle : ∀ b : B, n_min ≤ n b) :
    (Fintype.card B : ℝ) * bosonicEntropy n_min ≤ ∑ b : B, bosonicEntropy (n b) := by
  have hmono := bosonic_mode_entropy_nonneg_and_strict_mono.2.2.monotoneOn
  calc (Fintype.card B : ℝ) * bosonicEntropy n_min
      = ∑ _b : B, bosonicEntropy n_min := by simp
    _ ≤ ∑ b : B, bosonicEntropy (n b) := by
        refine Finset.sum_le_sum fun b _ => ?_
        exact hmono hmin (le_trans hmin (hle b)) (hle b)

/-- **Relative entropy (KL divergence) is nonnegative for positive finite distributions.** -/
theorem relative_entropy_nonneg {ι : Type*} [Fintype ι]
    (p q : ι → ℝ) (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    (hsp : ∑ i : ι, p i = 1) (hsq : ∑ i : ι, q i = 1) :
    0 ≤ ∑ i : ι, p i * Real.log (p i / q i) := by
  have hpt : ∀ i : ι, p i - q i ≤ p i * Real.log (p i / q i) := by
    intro i
    have hlog := Real.log_le_sub_one_of_pos (div_pos (hq i) (hp i))
    have hmul : p i * Real.log (q i / p i) ≤ q i - p i := by
      have := mul_le_mul_of_nonneg_left hlog (hp i).le
      have hsimp : p i * (q i / p i - 1) = q i - p i := by
        field_simp [(hp i).ne']
      linarith
    have hflip : Real.log (q i / p i) = -Real.log (p i / q i) := by
      rw [← Real.log_inv, inv_div]
    rw [hflip] at hmul
    linarith
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hpt i
  rw [Finset.sum_sub_distrib, hsp, hsq, sub_self] at hsum
  exact hsum

/-- **Under modular energy-area balance, the vacuum leaves the least room below the area cap.** -/
theorem vacuum_minimizes_room_under_area_cap
    {cap_vac cap S_vac S deltaK relEnt : ℝ}
    (hbal : cap - cap_vac = deltaK)
    (hrel : deltaK - (S - S_vac) = relEnt)
    (hnn : 0 ≤ relEnt) :
    room cap_vac S_vac ≤ room cap S ∧ (0 < relEnt → room cap_vac S_vac < room cap S) := by
  unfold room
  exact ⟨by linarith, fun _ => by linarith⟩

/-- **Unruh modular heat term `(2π/a) dE` is positive, rises with `dE`, and falls with `a`.** -/
theorem unruh_modular_area_bridge {a₁ a₂ dE₁ dE₂ : ℝ}
    (ha₁ : 0 < a₁) (_ha₂ : 0 < a₂) (hd₁ : 0 < dE₁)
    (ha_lt : a₁ < a₂) (hd_lt : dE₁ < dE₂) :
    0 < (2 * Real.pi / a₁) * dE₁ ∧
    (2 * Real.pi / a₁) * dE₁ < (2 * Real.pi / a₁) * dE₂ ∧
    (2 * Real.pi / a₂) * dE₁ < (2 * Real.pi / a₁) * dE₁ := by
  have hpi : 0 < 2 * Real.pi := by positivity
  refine ⟨by positivity, ?_, ?_⟩
  · exact mul_lt_mul_of_pos_left hd_lt (div_pos hpi ha₁)
  · exact mul_lt_mul_of_pos_right (div_lt_div_of_pos_left hpi ha₁ ha_lt) hd₁

end

end DimensionalUnification.Hangs.FieldCutAreaBound

#print axioms DimensionalUnification.Hangs.FieldCutAreaBound.bosonic_mode_entropy_nonneg_and_strict_mono
#print axioms DimensionalUnification.Hangs.FieldCutAreaBound.boundary_cut_area_lower_bound
#print axioms DimensionalUnification.Hangs.FieldCutAreaBound.relative_entropy_nonneg
#print axioms DimensionalUnification.Hangs.FieldCutAreaBound.vacuum_minimizes_room_under_area_cap
#print axioms DimensionalUnification.Hangs.FieldCutAreaBound.unruh_modular_area_bridge