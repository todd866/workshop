import DimensionalUnification.Hangs.Non3DPhysics

/-!
# Partial dimensionality, composite vs. prime frequencies, and the Jones–Temperley–Lieb locus

Follows up on the discoveries from `rust/fold-search`:

1. **Composites collapse to zero-detuning locks (`composite_collapses_resonance_to_zero`):**
   products `a * b` and prime powers `p^m` satisfy exact linear identities in `log`, adding zero
   independent torus dimensions.
2. **Distinct primes are linearly independent over `ℤ` (`distinct_primes_never_resonate`):**
   for distinct primes `p ≠ q`, no nonzero integer relation `k₁ log p + k₂ log q = 0` exists.
3. **Continuous partial dimensionality (`partial_dimension_interpolates_3_to_4`):**
   the Rényi-2 participation dimension `effDim4 λ = (3 + λ)² / (3 + λ²)` of three unit modes plus
   a fourth mode of weight `λ ∈ [0, 1]` interpolates strictly monotonically through `(3, 4)`.
4. **Jones–Temperley–Lieb braiding curve (`jones_temperley_lieb_curve_bounds`):**
   formalises `jonesCos δ = 1 / (2 sin(δ/2))` rediscovered blindly in `rust/fold-search`, proving
   exact endpoints `SU(2)_1` (`1/2`), Ising `SU(2)_2` (`1/√2`), and bounds `[1/2, 1)` on `(π/3, π]`.
5. **Fibonacci golden-ratio point (`fibonacci_golden_ratio_point`):**
   verifies `φ⁻¹ = (√5 - 1) / 2` satisfies `φ⁻¹ ∈ (0, 1)`, `φ⁻¹² + φ⁻¹ = 1`, and
   `1 / (2 · (φ / 2)) = φ⁻¹`.

**What is taken.** Classical definitions of Rényi-2 participation dimension and the
Jones–Temperley–Lieb parameterization.

**What is not shown.** The exact dynamical mechanism fixing `β_freeze` or `Ω_c / Ω_b ≈ 5.39`.
-/

namespace DimensionalUnification.Hangs.PartialDimensionAndBraids

noncomputable section

/-- **Composites and prime powers collapse to exact zero-detuning relations.** They add zero new
independent frequency dimensions beyond their prime factors. -/
theorem composite_collapses_resonance_to_zero {a b p m : ℕ}
    (ha : 0 < a) (hb : 0 < b) :
    (1 : ℝ) * Real.log ((a * b : ℕ) : ℝ) - (1 : ℝ) * Real.log (a : ℝ) -
      (1 : ℝ) * Real.log (b : ℝ) = 0 ∧
    Real.log ((p ^ m : ℕ) : ℝ) = (m : ℝ) * Real.log (p : ℝ) := by
  constructor
  · rw [Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.mpr ha.ne') (Nat.cast_ne_zero.mpr hb.ne')]
    ring
  · rw [Nat.cast_pow, Real.log_pow]

private theorem distinct_prime_pow_ne {p q m n : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) (hmn : m ≠ 0 ∨ n ≠ 0) :
    p ^ m ≠ q ^ n := by
  intro heq
  rcases hmn with hm | hn
  · have hdp : p ∣ q ^ n := by
      rw [← heq]
      exact dvd_pow_self p hm
    have hdq : p ∣ q := hp.dvd_of_dvd_pow hdp
    exact hne ((Nat.prime_dvd_prime_iff_eq hp hq).mp hdq)
  · have hdq : q ∣ p ^ m := by
      rw [heq]
      exact dvd_pow_self q hn
    have hdp : q ∣ p := hq.dvd_of_dvd_pow hdq
    exact hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp hdp).symm

private theorem pow_eq_of_nat_log_eq {p q m n : ℕ} (hp : 0 < p) (hq : 0 < q)
    (h : (m : ℝ) * Real.log (p : ℝ) = (n : ℝ) * Real.log (q : ℝ)) :
    p ^ m = q ^ n := by
  have hp_r : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have hq_r : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hexp : Real.exp ((m : ℝ) * Real.log (p : ℝ)) = Real.exp ((n : ℝ) * Real.log (q : ℝ)) :=
    congrArg Real.exp h
  rw [Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log hp_r, Real.exp_log hq_r] at hexp
  exact_mod_cast hexp

/-- **Distinct primes never resonate.** No nonzero integer combination `k₁ log p + k₂ log q`
vanishes when `p` and `q` are distinct primes. -/
theorem distinct_primes_never_resonate {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    {k₁ k₂ : ℤ} (hnz : k₁ ≠ 0 ∨ k₂ ≠ 0) :
    (k₁ : ℝ) * Real.log (p : ℝ) + (k₂ : ℝ) * Real.log (q : ℝ) ≠ 0 := by
  intro heq
  have hlp : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
  have hlq : 0 < Real.log (q : ℝ) := Real.log_pos (by exact_mod_cast hq.one_lt)
  by_cases h1 : 0 ≤ k₁ <;> by_cases h2 : 0 ≤ k₂
  · have h1r : (0 : ℝ) ≤ (k₁ : ℝ) := by exact_mod_cast h1
    have h2r : (0 : ℝ) ≤ (k₂ : ℝ) := by exact_mod_cast h2
    rcases hnz with hk1 | hk2
    · have : (0 : ℝ) < (k₁ : ℝ) := by exact_mod_cast (lt_of_le_of_ne h1 hk1.symm)
      nlinarith
    · have : (0 : ℝ) < (k₂ : ℝ) := by exact_mod_cast (lt_of_le_of_ne h2 hk2.symm)
      nlinarith
  · push Not at h2
    set m : ℕ := k₁.toNat
    set n : ℕ := (-k₂).toNat
    have hm : (m : ℝ) = (k₁ : ℝ) := by exact_mod_cast Int.toNat_of_nonneg h1
    have hn : (n : ℝ) = -(k₂ : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ -k₂)
    have hlog : (m : ℝ) * Real.log (p : ℝ) = (n : ℝ) * Real.log (q : ℝ) := by
      rw [hm, hn]; linarith
    have hpow := pow_eq_of_nat_log_eq hp.pos hq.pos hlog
    have hnpos : n ≠ 0 := by omega
    exact distinct_prime_pow_ne hp hq hne (Or.inr hnpos) hpow
  · push Not at h1
    set m : ℕ := (-k₁).toNat
    set n : ℕ := k₂.toNat
    have hm : (m : ℝ) = -(k₁ : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ -k₁)
    have hn : (n : ℝ) = (k₂ : ℝ) := by exact_mod_cast Int.toNat_of_nonneg h2
    have hlog : (m : ℝ) * Real.log (p : ℝ) = (n : ℝ) * Real.log (q : ℝ) := by
      rw [hm, hn]; linarith
    have hpow := pow_eq_of_nat_log_eq hp.pos hq.pos hlog
    have hmpos : m ≠ 0 := by omega
    exact distinct_prime_pow_ne hp hq hne (Or.inl hmpos) hpow
  · push Not at h1 h2
    have h1r : (k₁ : ℝ) < 0 := by exact_mod_cast h1
    have h2r : (k₂ : ℝ) < 0 := by exact_mod_cast h2
    nlinarith

/-- Rényi-2 participation dimension of three unit modes plus one partially coupled mode `λ`. -/
def effDim4 (lam : ℝ) : ℝ := (3 + lam) ^ 2 / (3 + lam ^ 2)

/-- **Continuous partial dimensionality between `3` and `4`.** As the 4th mode weight `λ` climbs
from `0` to `1`, `effDim4 λ` interpolates strictly monotonically through `(3, 4)`. -/
theorem partial_dimension_interpolates_3_to_4 :
    effDim4 0 = 3 ∧
    effDim4 1 = 4 ∧
    (∀ lam : ℝ, 0 < lam → lam < 1 → 3 < effDim4 lam ∧ effDim4 lam < 4) ∧
    (∀ lam₁ lam₂ : ℝ, 0 ≤ lam₁ → lam₁ < lam₂ → lam₂ ≤ 1 → effDim4 lam₁ < effDim4 lam₂) := by
  refine ⟨by unfold effDim4; norm_num, by unfold effDim4; norm_num, ?_, ?_⟩
  · intro lam h0 h1
    unfold effDim4
    have hd : 0 < 3 + lam ^ 2 := by positivity
    constructor
    · exact (lt_div_iff₀ hd).mpr (by nlinarith)
    · exact (div_lt_iff₀ hd).mpr (by nlinarith)
  · intro x y hx hxy hy
    unfold effDim4
    have hdx : 0 < 3 + x ^ 2 := by positivity
    have hdy : 0 < 3 + y ^ 2 := by positivity
    rw [div_lt_div_iff₀ hdx hdy]
    have hfac :
        (3 + y) ^ 2 * (3 + x ^ 2) - (3 + x) ^ 2 * (3 + y ^ 2) =
          6 * (y - x) * (4 - (1 + x) * (1 + y)) := by ring
    have hpos1 : 0 < y - x := by linarith
    have hpos2 : 0 < 4 - (1 + x) * (1 + y) := by nlinarith
    have hpos : 0 < 6 * (y - x) * (4 - (1 + x) * (1 + y)) := by positivity
    linarith

/-- Continuous Jones–Temperley–Lieb braiding locus rediscovered in `rust/fold-search`. -/
def jonesCos (δ : ℝ) : ℝ := 1 / (2 * Real.sin (δ / 2))

/-- **Endpoints and range of the Jones–Temperley–Lieb curve.** Covers `SU(2)_1` (`δ = π`, `1/2`),
Ising `SU(2)_2` (`δ = π/2`, `1/√2`), and stays inside `[1/2, 1)` across `(π/3, π]`. -/
theorem jones_temperley_lieb_curve_bounds {δ : ℝ} (hlo : Real.pi / 3 < δ) (hhi : δ ≤ Real.pi) :
    jonesCos Real.pi = 1 / 2 ∧
    jonesCos (Real.pi / 2) = 1 / Real.sqrt 2 ∧
    1 / 2 ≤ jonesCos δ ∧
    jonesCos δ < 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [jonesCos, Real.sin_pi_div_two]
  · unfold jonesCos
    rw [show Real.pi / 2 / 2 = Real.pi / 4 by ring, Real.sin_pi_div_four]
    have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [hs2]
  · unfold jonesCos
    have hmem1 : Real.pi / 6 ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have hmem2 : δ / 2 ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by linarith [Real.pi_pos], by linarith⟩
    have hsin_gt : (1 : ℝ) / 2 < Real.sin (δ / 2) := by
      have := Real.strictMonoOn_sin hmem1 hmem2 (by linarith)
      rwa [Real.sin_pi_div_six] at this
    have hsin_le : Real.sin (δ / 2) ≤ 1 := Real.sin_le_one _
    have hden_pos : 0 < 2 * Real.sin (δ / 2) := by linarith
    rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) hden_pos]
    linarith
  · unfold jonesCos
    have hmem1 : Real.pi / 6 ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have hmem2 : δ / 2 ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by linarith [Real.pi_pos], by linarith⟩
    have hsin_gt : (1 : ℝ) / 2 < Real.sin (δ / 2) := by
      have := Real.strictMonoOn_sin hmem1 hmem2 (by linarith)
      rwa [Real.sin_pi_div_six] at this
    have hden_pos : 0 < 2 * Real.sin (δ / 2) := by linarith
    exact (div_lt_one hden_pos).mpr (by linarith)

/-- **Fibonacci `SU(2)_3` golden-ratio point on the Jones–Temperley–Lieb curve.** -/
theorem fibonacci_golden_ratio_point :
    let phi_inv : ℝ := (Real.sqrt 5 - 1) / 2
    let phi : ℝ := (Real.sqrt 5 + 1) / 2
    0 < phi_inv ∧ phi_inv < 1 ∧ phi_inv ^ 2 + phi_inv = 1 ∧ 1 / (2 * (phi / 2)) = phi_inv := by
  have hs5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h2 : (2 : ℝ) < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h3 : Real.sqrt 5 < 3 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  refine ⟨by linarith, by linarith, by nlinarith, ?_⟩
  have hphi_pos : (Real.sqrt 5 + 1) ≠ 0 := by linarith
  have hmul : (Real.sqrt 5 + 1) * ((Real.sqrt 5 - 1) / 2) = 2 := by nlinarith
  field_simp [hphi_pos]
  linarith

end

end DimensionalUnification.Hangs.PartialDimensionAndBraids

#print axioms DimensionalUnification.Hangs.PartialDimensionAndBraids.composite_collapses_resonance_to_zero
#print axioms DimensionalUnification.Hangs.PartialDimensionAndBraids.distinct_primes_never_resonate
#print axioms DimensionalUnification.Hangs.PartialDimensionAndBraids.partial_dimension_interpolates_3_to_4
#print axioms DimensionalUnification.Hangs.PartialDimensionAndBraids.jones_temperley_lieb_curve_bounds
#print axioms DimensionalUnification.Hangs.PartialDimensionAndBraids.fibonacci_golden_ratio_point
