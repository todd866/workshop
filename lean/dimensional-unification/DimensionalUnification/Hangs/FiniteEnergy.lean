import DimensionalUnification.Hangs.SharedModes

/-!
# An interaction of finite energy leaves no complete record

`SharedModes` finds two ways to come down to the fold. Hold the total strength of an interaction fixed, and no record is left. Hold the coupling to
each mode fixed, and the record becomes complete. This file finds what decides between them: whether the energy of the interaction is finite.

* `phase_near`: **the total strength is an energy.** The phase that is left differs from `E t` by at most `E / log 2`, for every `t ≥ 0`. A phase
  that runs at a steady rate is an energy, and `E` is the total strength.
* `record_le`: **a finite energy leaves a bounded record.** The decoherence exponent is at most `(2 / log 2) E`, at every `t`, for any weights.
  `record_sharp`: with all the energy in the mode `2` it gets there. No mode of a prime is slower than `log 2`, and that is the reason.
* `warm_le`: the modes have heat of their own, and heat makes a record larger. At `β ≥ 1` this is by a factor of three at most.
  `visibility_ge`: so some interference is always left, down to the fold itself.
* `complete_needs_energy`: **a record can only become complete if the energy passes every bound.** That is what happens in
  `SharedModes.fold_decoheres`.
* `finite_energy_is_clean`: **take any weights that stay bounded in each mode while the total passes every bound, and hold the energy at `E`.
  Then no record is left at any `t`, heat included, and the phase is `E t`.** `fold_is_clean_warm` is the case of the Boltzmann weights at the fold.

**How this is meant.** What meets the fold with a finite energy is handed over to every mode at once, and none of them has a record of it. The
interaction is all there. A finished measurement would need an energy with no bound. `Temperature` puts a horizon at the fold, so this is a reading of
what enters a black hole: it goes back into the whole and is not measured. It is a reading and is not shown.

**How it goes with a horizon that decoheres.** Seen from outside, a horizon goes on decohering a body, at a steady rate. With a finite total coupling
that needs modes that are coupled jointly (`HorizonDecoherence.two_modes_gapless`), and `HorizonDecoherence.single_modes_bounded` has the bounded
record of single modes, without the energy and without the limit. With the weights of the fold, which have no finite total, single modes can give it
too, in Killing time and with an energy that has no bound: `OutsideClock`.

**What is known already.** That there is no complete decoherence where the frequencies have a lowest one, and the factor for the heat, are known for
the independent boson model.

**What is taken.** All that `SharedModes` takes. That the energy is finite. That a mode in its thermal state at `β` has its exponent multiplied by
`coth (β log p / 2)`: this is `heat` (`heat_eq_coth`), and it is
put in, not derived. **Not shown.** That what falls in couples to the modes one at a time. What
brings the weights to the fold.
-/

namespace DimensionalUnification.FiniteEnergy

open Filter Topology Set
open DimensionalUnification.SharedModes

noncomputable section

variable {c : Nat.Primes → ℝ} {E t β : ℝ}

theorem total_le_energy (h0 : ∀ p, 0 ≤ c p) (hE : HasSum (fun p => c p * freq p) E) : ∑' p, c p ≤ E / Real.log 2 := by
  rw [le_div_iff₀ log_two_pos, ← tsum_mul_right, ← hE.tsum_eq]
  exact ((summable_of_strength h0 hE).mul_right _).tsum_le_tsum (fun p => mul_le_mul_of_nonneg_left (log_two_le p) (h0 p)) hE.summable

/-- **THEOREM** (the total strength is an energy). The phase runs at the rate `E`, to within a bounded amount. -/
theorem phase_near (h0 : ∀ p, 0 ≤ c p) (hE : HasSum (fun p => c p * freq p) E) (t : ℝ) : |phase c t - E * t| ≤ E / Real.log 2 := by
  have hc := summable_of_strength h0 hE
  have b : ∀ p, ‖c p * Real.sin (freq p * t)‖ ≤ c p := fun p => by
    rw [norm_mul, Real.norm_of_nonneg (h0 p)]
    exact mul_le_of_le_one_right (h0 p) (Real.abs_sin_le_one _)
  have hs : Summable fun p => c p * Real.sin (freq p * t) := .of_norm_bounded hc b
  have e : phase c t = E * t - ∑' p, c p * Real.sin (freq p * t) := by
    rw [← ((hE.mul_right t).sub hs.hasSum).tsum_eq]
    exact tsum_congr fun p => by ring
  rw [e, sub_sub_cancel_left, abs_neg]
  exact (tsum_of_norm_bounded hc.hasSum b).trans (total_le_energy h0 hE)

theorem decay_le_total (h0 : ∀ p, 0 ≤ c p) (hc : Summable c) (t : ℝ) : decay c t ≤ 2 * ∑' p, c p := by
  rw [← tsum_mul_left]
  exact (summable_term h0 hc t).tsum_le_tsum (term_le h0 t) (hc.mul_left 2)

/-- **THEOREM** (a finite energy leaves a bounded record). -/
theorem record_le (h0 : ∀ p, 0 ≤ c p) (hE : HasSum (fun p => c p * freq p) E) (t : ℝ) : decay c t ≤ 2 / Real.log 2 * E := by
  refine (decay_le_total h0 (summable_of_strength h0 hE) t).trans ?_
  calc 2 * ∑' p, c p ≤ 2 * (E / Real.log 2) := mul_le_mul_of_nonneg_left (total_le_energy h0 hE) two_pos.le
    _ = 2 / Real.log 2 * E := by ring

/-- The slowest mode. -/
def two : Nat.Primes := ⟨2, Nat.prime_two⟩

/-- **THEOREM** (the bound is reached). Put all the energy into the mode `2`, and wait half its period. -/
theorem record_sharp (E : ℝ) : HasSum (fun p => (Pi.single two (E / Real.log 2) : Nat.Primes → ℝ) p * freq p) E ∧
    decay (Pi.single two (E / Real.log 2)) (Real.pi / Real.log 2) = 2 / Real.log 2 * E := by
  have f : freq two = Real.log 2 := by simp [freq, two]
  have l := log_two_pos.ne'
  constructor
  · have := hasSum_single (f := fun p => (Pi.single two (E / Real.log 2) : Nat.Primes → ℝ) p * freq p) two fun p hp => by
      rw [Pi.single_eq_of_ne hp, zero_mul]
    rwa [Pi.single_eq_same, f, div_mul_cancel₀ _ l] at this
  · rw [decay, tsum_eq_single two fun p hp => by rw [Pi.single_eq_of_ne hp, zero_mul], Pi.single_eq_same, f, mul_div_cancel₀ _ l, Real.cos_pi]
    ring

/-! ## With the heat of the modes -/

/-- `coth (β log p / 2)`: how much the heat of the mode `p` adds to a record in it. -/
def heat (β : ℝ) (p : Nat.Primes) : ℝ := (1 + boltzmann β p) / (1 - boltzmann β p)

theorem heat_eq_coth (h : 1 ≤ β) (p : Nat.Primes) : heat β p = Real.cosh (β * freq p / 2) / Real.sinh (β * freq p / 2) := by
  have p0 : (0 : ℝ) < p := by exact_mod_cast p.2.pos
  have b : boltzmann β p = Real.exp (-(β * freq p / 2)) * Real.exp (-(β * freq p / 2)) := by
    rw [boltzmann, Real.rpow_def_of_pos p0, ← Real.exp_add]; congr 1; ring
  have x : Real.exp (β * freq p / 2) * Real.exp (-(β * freq p / 2)) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have pos : 0 < β * freq p / 2 := by have := freq_pos p; positivity
  have d : 1 - boltzmann β p ≠ 0 := by linarith [boltzmann_le_half h p]
  rw [heat, div_eq_div_iff d (Real.sinh_pos_iff.2 pos).ne', Real.cosh_eq, Real.sinh_eq, b]
  linear_combination Real.exp (-(β * freq p / 2)) * x

theorem heat_bounds (h : 1 ≤ β) (p : Nat.Primes) : 0 ≤ heat β p ∧ heat β p ≤ 3 := by
  have a := boltzmann_le_half h p
  have b := boltzmann_pos β p
  exact ⟨div_nonneg (by linarith) (by linarith), by rw [heat, div_le_iff₀ (by linarith)]; linarith⟩

/-- The decoherence exponent when the modes are in their thermal state at `β`. -/
def warmDecay (β : ℝ) (c : Nat.Primes → ℝ) (t : ℝ) : ℝ := decay (fun p => c p * heat β p) t

theorem warm_nonneg (h : 1 ≤ β) (h0 : ∀ p, 0 ≤ c p) (t : ℝ) : 0 ≤ warmDecay β c t :=
  tsum_nonneg (term_nonneg (fun p => mul_nonneg (h0 p) (heat_bounds h p).1) t)

theorem warm_le_three (h : 1 ≤ β) (h0 : ∀ p, 0 ≤ c p) (hc : Summable c) (t : ℝ) : warmDecay β c t ≤ 3 * decay c t := by
  have k0 : ∀ p, 0 ≤ c p * heat β p := fun p => mul_nonneg (h0 p) (heat_bounds h p).1
  have k3 : ∀ p, c p * heat β p ≤ 3 * c p := fun p => by nlinarith [h0 p, (heat_bounds h p).2]
  rw [decay, ← tsum_mul_left]
  refine (summable_term k0 (.of_nonneg_of_le k0 k3 (hc.mul_left 3)) t).tsum_le_tsum (fun p => ?_) ((summable_term h0 hc t).mul_left 3)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (k3 p) (sub_nonneg.2 (Real.cos_le_one _))

/-- **THEOREM** (and with heat, up to the fold). -/
theorem warm_le (h : 1 ≤ β) (h0 : ∀ p, 0 ≤ c p) (hE : HasSum (fun p => c p * freq p) E) (t : ℝ) : warmDecay β c t ≤ 6 / Real.log 2 * E := by
  refine (warm_le_three h h0 (summable_of_strength h0 hE) t).trans ?_
  calc 3 * decay c t ≤ 3 * (2 / Real.log 2 * E) := mul_le_mul_of_nonneg_left (record_le h0 hE t) (by norm_num)
    _ = 6 / Real.log 2 * E := by ring

/-- **THEOREM** (some interference is always left), between two alternatives whose coupling strengths differ by `δ`. -/
theorem visibility_ge (h : 1 ≤ β) (h0 : ∀ p, 0 ≤ c p) (hE : HasSum (fun p => c p * freq p) E) (δ t : ℝ) :
    Real.exp (-(δ ^ 2 * (6 / Real.log 2 * E))) ≤ Real.exp (-(δ ^ 2 * warmDecay β c t)) :=
  Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left (warm_le h h0 hE t) (sq_nonneg δ)))

/-! ## What decides at the fold -/

variable {ι : Type*} {l : Filter ι} {C : ι → Nat.Primes → ℝ} {e b : ι → ℝ}

/-- **THEOREM** (a complete record needs an energy with no bound). -/
theorem complete_needs_energy (hb : ∀ i, 1 ≤ b i) (h0 : ∀ i p, 0 ≤ C i p) (he : ∀ i, HasSum (fun p => C i p * freq p) (e i))
    (h : Tendsto (fun i => warmDecay (b i) (C i) t) l atTop) : Tendsto e l atTop :=
  (tendsto_const_mul_atTop_of_pos (div_pos (by norm_num) log_two_pos : 0 < 6 / Real.log 2)).1
    (tendsto_atTop_mono (fun i => warm_le (hb i) (h0 i) (he i) t) h)

/-- **THEOREM** (a finite energy, spread over modes without end, leaves no record). The weights `C` are bounded in each mode, and their total passes
every bound. Scale them to the energy `E`. -/
theorem finite_energy_is_clean (hE : 0 ≤ E) (hb : ∀ i, 1 ≤ b i) (h0 : ∀ i p, 0 ≤ C i p) (he : ∀ i, HasSum (fun p => C i p * freq p) (e i))
    (pos : ∀ i, 0 < e i) (bdd : ∀ p, ∃ K, ∀ i, C i p ≤ K) (top : Tendsto e l atTop) (t : ℝ) :
    (∀ i, HasSum (fun p => E * (C i p / e i) * freq p) E) ∧ Tendsto (fun i => warmDecay (b i) (fun p => E * (C i p / e i)) t) l (𝓝 0) ∧
      Tendsto (fun i => phase (fun p => E * (C i p / e i)) t) l (𝓝 (E * t)) := by
  have k0 : ∀ i p, 0 ≤ C i p / e i := fun i p => div_nonneg (h0 i p) (pos i).le
  have k1 : ∀ i, HasSum (fun p => C i p / e i * freq p) 1 := fun i => by
    have := (he i).div_const (e i)
    rw [div_self (pos i).ne'] at this
    exact this.congr_fun fun p => by ring
  have kE : ∀ i, HasSum (fun p => E * (C i p / e i) * freq p) E := fun i => by
    have := (k1 i).mul_left E
    rw [mul_one] at this
    exact this.congr_fun fun p => by ring
  have k : ∀ p, Tendsto (fun i => C i p / e i) l (𝓝 0) := fun p => by
    obtain ⟨K, hK⟩ := bdd p
    exact squeeze_zero (k0 · p) (fun i => div_le_div_of_nonneg_right (hK i) (pos i).le) (top.const_div_atTop K)
  have hd : ∀ i, decay (fun p => E * (C i p / e i)) t = E * decay (fun p => C i p / e i) t := fun i => by
    rw [decay, decay, ← tsum_mul_left]
    exact tsum_congr fun p => mul_assoc _ _ _
  have hp : ∀ i, phase (fun p => E * (C i p / e i)) t = E * phase (fun p => C i p / e i) t := fun i => by
    rw [phase, phase, ← tsum_mul_left]
    exact tsum_congr fun p => mul_assoc _ _ _
  have n0 : ∀ i p, 0 ≤ E * (C i p / e i) := fun i p => mul_nonneg hE (k0 i p)
  refine ⟨kE, ?_, ?_⟩
  · have := (((clean_iff k0 k1).2 k t).const_mul E).const_mul 3
    rw [mul_zero, mul_zero] at this
    refine squeeze_zero (fun i => warm_nonneg (hb i) (n0 i) t) (fun i => ?_) this
    rw [← hd]
    exact warm_le_three (hb i) (n0 i) (summable_of_strength (n0 i) (kE i)) t
  · simp only [hp]
    exact (clean_phase k0 k1 k t).const_mul E

/-- **THEOREM** (at the fold). Weights in proportion to the Boltzmann weights at `β`, modes with the heat of `β`, and the energy held at `E`. -/
theorem fold_is_clean_warm (hE : 0 ≤ E) (t : ℝ) :
    Tendsto (fun β : Ioi (1 : ℝ) => warmDecay β (fun p => E * (boltzmann β p / strength β)) t) (comap Subtype.val (𝓝[>] 1)) (𝓝 0) ∧
      Tendsto (fun β : Ioi (1 : ℝ) => phase (fun p => E * (boltzmann β p / strength β)) t) (comap Subtype.val (𝓝[>] 1)) (𝓝 (E * t)) :=
  (finite_energy_is_clean (C := fun β : Ioi (1 : ℝ) => boltzmann β) (e := fun β => strength β) (b := fun β => β) hE (fun β => (mem_Ioi.1 β.2).le)
    (fun β p => (boltzmann_pos β p).le) (fun β => (summable_strength β.2).hasSum) (fun β => strength_pos β.2)
    (fun p => ⟨1 / 2, fun β => boltzmann_le_half (mem_Ioi.1 β.2).le p⟩) (strength_unbounded.comp tendsto_comap) t).2

end

end DimensionalUnification.FiniteEnergy

#print axioms DimensionalUnification.FiniteEnergy.phase_near
#print axioms DimensionalUnification.FiniteEnergy.record_le
#print axioms DimensionalUnification.FiniteEnergy.record_sharp
#print axioms DimensionalUnification.FiniteEnergy.warm_le
#print axioms DimensionalUnification.FiniteEnergy.visibility_ge
#print axioms DimensionalUnification.FiniteEnergy.complete_needs_energy
#print axioms DimensionalUnification.FiniteEnergy.finite_energy_is_clean
#print axioms DimensionalUnification.FiniteEnergy.fold_is_clean_warm
