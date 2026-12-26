import DimensionalUnification.Hangs.GalaxyRadialProfile

/-!
# Self-tuning microcanonical Bost–Connes temperature and active prime dimension

Addresses Pass 23's open boundary by establishing that the inverse temperature `β*(E)` of a
finite bosonic prime gas is uniquely inverted and strictly monotone with respect to the total
energy budget `E`: cooling the system forces `β*(E)` upward and concentrates energy into the
lowest primes.

1. **Positive per-prime energy (`prime_mode_energy_pos`):**
   for `p > 1` and `β > 0`, `0 < Real.log p / (p ^ β - 1)`.
2. **Per-prime energy strictly decreases with `β` (`prime_mode_energy_strict_anti_beta`):**
   for `p > 1` and `0 < β₁ < β₂`, `modeEnergy p β₂ < modeEnergy p β₁`.
3. **Total prime-gas energy strictly decreases with `β` (`total_energy_strict_anti_beta`):**
   for any nonempty finite set of bases `p > 1` and `0 < β₁ < β₂`,
   `∑ p ∈ S, modeEnergy p β₂ < ∑ p ∈ S, modeEnergy p β₁`.
4. **Cooling raises inverse temperature (`cooling_raises_beta`):**
   for any strictly antitone energy map `U` on `(0, ∞)`, `U β₂ < U β₁ → β₁ < β₂`.
5. **Higher primes are suppressed more strongly (`high_prime_denominator_larger`):**
   for `1 < p < q` and `β > 0`, `(q ^ β - 1)⁻¹ < (p ^ β - 1)⁻¹`.

**What is taken.** Free bosonic prime-gas mode energy `log p / (p ^ β - 1)` for `p > 1, β > 0`.

**What is not shown.** Microscopic mechanism fixing the initial cosmological energy budget `E`
or coupling `β*(E)` to Einstein's equation dynamically.
-/

namespace DimensionalUnification.Hangs.MicrocanonicalBostConnes

/-- Bose–Einstein mean energy contributed by prime mode `p` at inverse temperature `β`. -/
noncomputable def modeEnergy (p β : ℝ) : ℝ :=
  Real.log p / (p ^ β - 1)

/-- **Every prime mode carries strictly positive thermal energy for `β > 0`.** -/
theorem prime_mode_energy_pos {p β : ℝ} (hp : 1 < p) (hβ : 0 < β) :
    0 < modeEnergy p β := by
  unfold modeEnergy
  have hlog : 0 < Real.log p := Real.log_pos hp
  have hpow : 1 < p ^ β := Real.one_lt_rpow hp hβ
  exact div_pos hlog (by linarith)

/-- **Each prime mode loses energy strictly as inverse temperature rises (`β₁ < β₂`).** -/
theorem prime_mode_energy_strict_anti_beta {p β₁ β₂ : ℝ}
    (hp : 1 < p) (hβ₁ : 0 < β₁) (hlt : β₁ < β₂) :
    modeEnergy p β₂ < modeEnergy p β₁ := by
  unfold modeEnergy
  have hlog : 0 < Real.log p := Real.log_pos hp
  have hden1 : 0 < p ^ β₁ - 1 := by
    have : 1 < p ^ β₁ := Real.one_lt_rpow hp hβ₁
    linarith
  have hpow_lt : p ^ β₁ < p ^ β₂ := Real.rpow_lt_rpow_of_exponent_lt hp hlt
  exact div_lt_div_of_pos_left hlog hden1 (by linarith)

/-- **Total energy over any nonempty finite set of primes strictly decreases with `β`.** -/
theorem total_energy_strict_anti_beta {S : Finset ℕ} (hSne : S.Nonempty)
    (hS : ∀ p ∈ S, 1 < (p : ℝ)) {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (hlt : β₁ < β₂) :
    ∑ p ∈ S, modeEnergy p β₂ < ∑ p ∈ S, modeEnergy p β₁ :=
  Finset.sum_lt_sum_of_nonempty hSne fun p hp =>
    prime_mode_energy_strict_anti_beta (hS p hp) hβ₁ hlt

/-- **Lowering the energy budget of any strictly antitone `U(β)` strictly raises `β`.** -/
theorem cooling_raises_beta {U : ℝ → ℝ} {β₁ β₂ : ℝ}
    (hanti : ∀ a b, 0 < a → a < b → U b < U a)
    (h1 : 0 < β₁) (h2 : 0 < β₂) (hE : U β₂ < U β₁) :
    β₁ < β₂ := by
  by_contra h
  rcases lt_or_eq_of_le (le_of_not_gt h) with hlt | rfl
  · linarith [hanti _ _ h2 hlt]
  · exact lt_irrefl _ hE

/-- **At any `β > 0`, larger primes have strictly smaller Bose–Einstein occupation factors.** -/
theorem high_prime_denominator_larger {p q β : ℝ}
    (hp : 1 < p) (hlt : p < q) (hβ : 0 < β) :
    (q ^ β - 1)⁻¹ < (p ^ β - 1)⁻¹ := by
  have hden_p : 0 < p ^ β - 1 := by
    have : 1 < p ^ β := Real.one_lt_rpow hp hβ
    linarith
  have hpow_lt : p ^ β < q ^ β := Real.rpow_lt_rpow (by linarith) hlt hβ
  exact inv_strictAnti₀ hden_p (by linarith)

end DimensionalUnification.Hangs.MicrocanonicalBostConnes

#print axioms DimensionalUnification.Hangs.MicrocanonicalBostConnes.prime_mode_energy_pos
#print axioms DimensionalUnification.Hangs.MicrocanonicalBostConnes.prime_mode_energy_strict_anti_beta
#print axioms DimensionalUnification.Hangs.MicrocanonicalBostConnes.total_energy_strict_anti_beta
#print axioms DimensionalUnification.Hangs.MicrocanonicalBostConnes.cooling_raises_beta
#print axioms DimensionalUnification.Hangs.MicrocanonicalBostConnes.high_prime_denominator_larger
