import DimensionalUnification.Hangs.Levels

/-!
# How long a horizon goes on decohering a body

A body is held still, in a superposition of two places, outside a horizon. Its field past the horizon differs a little between the two branches. The
longer the body is held, the less the two can interfere: the horizon decoheres it. This is known to go on at a steady rate (Danielson,
Satishchandran and Wald, arXiv:2205.06279). Here we ask what the modes at the horizon must be like for that.

The horizon responds through oscillators, each with a frequency `ω` and a coupling. The couplings are a spectral density, a measure `μ` on the
frequencies. `decoherence μ T` is the decoherence functional after a time `T`, and `visibility μ T` is the visibility of the interference that is
left.

**For any horizon and any spectral density.**
* `bounded_iff`: **the exact condition.** The decoherence stays bounded for ever exactly when `∫ dμ/ω²` is finite. So it is the low frequencies that
  decide.
* `bounded_of_gap`: if the spectrum has a gap, the decoherence is never complete. `visibility_of_gap`: a fixed visibility is left, however long the
  body is held.
* `decoherence_linear`: if the spectral density does not vanish at zero frequency, the decoherence grows at least in proportion to the time.
* `thermal_decoherence`: that is so at a horizon with friction `γ` and surface gravity `κ`. The rate is at least `4γκ/π²`. It has the temperature as
  a factor, so this bound vanishes for a cold horizon.
* `revival`: with finitely many oscillators, the interference revives, as nearly in full as we like and as late as we like.

**Area quantisation.** If area comes in quanta of size `a`, a horizon can absorb no frequency below `κa/8πGħ` (`area_quantum_gap`). So the
decoherence is bounded (`area_quantum_bounded`).

**The whole.** An observable of the whole is quadratic in its state, so it oscillates at the difference of two levels (`observed_frequency`).
* `one_mode_gap`: an observable of one mode is constant or oscillates at the frequency `log 2` or above. `single_modes_bounded`: so **a horizon that
  couples to the modes of the whole one at a time stops decohering**, however many modes it couples to, if the total coupling is finite.
* `two_modes_gapless`: joint observables of two modes have no gap. `two_modes_unbounded`: and with some couplings of finite total, the decoherence
  passes every bound.

So with a finite total coupling, a horizon that goes on decohering must couple to modes jointly. That is a condition on its coupling. The other way
is a coupling with no finite total: `OutsideClock`.

**Why it would couple to them jointly: things cross a horizon, and then have crossed.** The energy flux is an observable of the whole, so it
oscillates at the differences of its levels, each with some amplitude `c` (`flux`). Its constant part is `steadyFlux c`, and the amplitudes add up
to `total c`.
* `single_modes_even`: from one mode at a time, the flux is even for ever. Over any stretch `T`, wherever it is taken, what crosses is `T` times the
  constant part, to within `2 * total / log 2`. `no_long_quiet`: so a quiet stretch has a longest length, at any finite total.
* `two_modes_quiet`: from two modes jointly, the flux can be as small as we like for as long as we like, at the same constant part, `1`, and the
  same total, `2`.
* `quiet_needs_coherence`: so a horizon with quiet stretches of every length, at one constant part and one total, does not couple to one mode at a
  time.

`HorizonCoupling` finds from gravity which modes: every one, but for a thin set. It does not say whether the coupling is joint.

**What would decide it.** Whether there is a lowest frequency that a horizon can absorb. That is also what sets the tidal heating of a black hole by
a companion, so it can be looked for in gravitational waves (Agullo and others, arXiv:2007.13761).

**What is known already.** The steady rate, and that it is friction times temperature: Wilson-Gerow, Dugad and Chen (arXiv:2405.00804), Biggs and
Maldacena (arXiv:2405.02227). That area quantisation stops it: Fahn and Pesci (arXiv:2507.16911, arXiv:2507.18709), who work out the level that it
settles at. The rate at a rotating hole: Gralla and Wei (arXiv:2311.11461).

**What is taken.** That each of the two branches has its own field at the horizon, and not both their mean (`SuperposedBodies`). That the horizon
responds as a bath of oscillators, each driven by a constant force while the body is held, so that `n` quanta leave the visibility `exp(-n/2)`. That
the spectral density at a horizon is that of friction at its temperature. The size of `γ` is not worked out here: for gravity see
`HorizonDissipation`. The frequencies of the whole are in one fixed unit of its parameter `t`. That a horizon has quiet stretches of every length at
a bounded total amplitude, in the time that this parameter gives.

**What is not shown.** How strongly modes are coupled jointly. With a finite total the quiet is long but not for ever: energy that crosses once and
never again needs infinitely many frequencies with no finite total, and that limit is not taken here. For two modes the bound is passed at some
times. Between them some of the interference may revive.
-/

namespace DimensionalUnification.HorizonDecoherence

open MeasureTheory Filter Topology Set
open DimensionalUnification.Whole DimensionalUnification.S0 DimensionalUnification.Levels
open scoped ENNReal NNReal ComplexConjugate

noncomputable section

/-! ## The decoherence functional -/

/-- The squared response at the frequency `ω` to a constant force for a time `T`. -/
def response (ω T : ℝ) : ℝ := (T * Real.sinc (ω * T / 2)) ^ 2

theorem response_of_ne {ω : ℝ} (h : ω ≠ 0) (T : ℝ) : response ω T = 4 * Real.sin (ω * T / 2) ^ 2 / ω ^ 2 := by
  rcases eq_or_ne T 0 with rfl | hT
  · simp [response]
  rw [response, Real.sinc_of_ne_zero (by positivity)]
  field_simp
  ring

theorem response_zero (T : ℝ) : response 0 T = T ^ 2 := by simp [response]

theorem response_nonneg (ω T : ℝ) : 0 ≤ response ω T := sq_nonneg _

/-- It is the squared modulus of the Fourier integral of the force. -/
theorem response_eq (ω T : ℝ) : response ω T = ‖∫ t in (0 : ℝ)..T, Complex.exp (ω * Complex.I * t)‖ ^ 2 := by
  rcases eq_or_ne ω 0 with rfl | h
  · simp [response_zero]
  have hc : (ω : ℂ) * Complex.I ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.2 h) Complex.I_ne_zero
  have e : (ω : ℂ) * Complex.I * T = Complex.I * ((ω * T : ℝ) : ℂ) := by push_cast; ring
  have n1 : ‖(ω : ℂ) * Complex.I‖ = |ω| := by rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  rw [integral_exp_mul_complex hc, Complex.ofReal_zero, mul_zero, Complex.exp_zero, e, norm_div,
    Complex.norm_exp_I_mul_ofReal_sub_one, n1, div_pow, response_of_ne h, sq_abs, Real.norm_eq_abs, sq_abs]
  ring

theorem continuous_response : Continuous fun x : ℝ × ℝ => response x.1 x.2 := by
  unfold response
  exact (continuous_snd.mul (Real.continuous_sinc.comp ((continuous_fst.mul continuous_snd).div_const 2))).pow 2

/-- **The decoherence functional** of the two branches after a time `T`. The visibility is `exp` of minus half of it. -/
def decoherence (μ : Measure ℝ) (T : ℝ) : ℝ≥0∞ := ∫⁻ ω, ENNReal.ofReal (response ω T) ∂μ

/-- **The visibility** of the interference that is left. -/
def visibility (μ : Measure ℝ) (T : ℝ) : ℝ := Real.exp (-(decoherence μ T).toReal / 2)

/-- The low-frequency weight, `∫ dμ/ω²`. -/
def slow (μ : Measure ℝ) : ℝ≥0∞ := ∫⁻ ω, (ENNReal.ofReal (ω ^ 2))⁻¹ ∂μ

variable {μ : Measure ℝ}

theorem ofReal_response_le (ω T : ℝ) : ENNReal.ofReal (response ω T) ≤ 4 * (ENNReal.ofReal (ω ^ 2))⁻¹ := by
  rcases eq_or_ne ω 0 with rfl | h
  · simp
  have hω : 0 < ω ^ 2 := by positivity
  rw [← ENNReal.ofReal_inv_of_pos hω, show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by simp, ← ENNReal.ofReal_mul (by norm_num)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [response_of_ne h, div_eq_mul_inv]
  gcongr
  nlinarith [Real.sin_sq_le_one (ω * T / 2)]

theorem decoherence_le_slow (T : ℝ) : decoherence μ T ≤ 4 * slow μ := by
  rw [slow, ← lintegral_const_mul' _ _ (by simp)]
  exact lintegral_mono fun ω => ofReal_response_le ω T

/-- Integrated over the time, an oscillator whose phase has had time to change responds at least so much. -/
theorem le_integral_response {ω X : ℝ} (h : 2 ≤ |ω| * X) : X / ω ^ 2 ≤ ∫ T in (0 : ℝ)..X, response ω T := by
  have hω : ω ≠ 0 := by rintro rfl; norm_num at h
  have e : ∫ T in (0 : ℝ)..X, response ω T = 2 / ω ^ 2 * (X - Real.sin (ω * X) / ω) := by
    have : ∀ T, response ω T = 2 / ω ^ 2 * (1 - Real.cos (ω * T)) := fun T => by
      rw [response_of_ne hω, show ω * T = 2 * (ω * T / 2) by ring, Real.cos_two_mul, ← Real.sin_sq_add_cos_sq (ω * T / 2)]
      ring_nf
    simp only [this]
    have hi : IntervalIntegrable (fun T => Real.cos (ω * T)) volume 0 X := (by fun_prop : Continuous _).intervalIntegrable _ _
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub intervalIntegrable_const hi, intervalIntegral.integral_const,
      intervalIntegral.integral_comp_mul_left (fun x => Real.cos x) hω, integral_cos]
    simp only [mul_zero, Real.sin_zero, sub_zero, smul_eq_mul, mul_one]
    ring
  rw [e]
  have ha : 0 < |ω| := abs_pos.2 hω
  have hs : Real.sin (ω * X) / ω ≤ X / 2 := by
    refine (le_abs_self _).trans ?_
    rw [abs_div, div_le_iff₀ ha]
    nlinarith [Real.abs_sin_le_one (ω * X)]
  have hp : 0 < ω ^ 2 := by positivity
  rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hp]
  linarith

theorem measurableSet_turned (X : ℝ) : MeasurableSet {ω : ℝ | 2 ≤ |ω| * X} :=
  measurableSet_le measurable_const (by fun_prop)

theorem slow_part_le [SFinite μ] {B : ℝ≥0∞} (hB : ∀ T, decoherence μ T ≤ B) {X : ℝ} (hX : 0 < X) :
    ∫⁻ ω in {ω : ℝ | 2 ≤ |ω| * X}, (ENNReal.ofReal (ω ^ 2))⁻¹ ∂μ ≤ B := by
  have hX0 : ENNReal.ofReal X ≠ 0 := (ENNReal.ofReal_pos.2 hX).ne'
  have key : ENNReal.ofReal X * ∫⁻ ω in {ω : ℝ | 2 ≤ |ω| * X}, (ENNReal.ofReal (ω ^ 2))⁻¹ ∂μ ≤ ENNReal.ofReal X * B := by
    calc ENNReal.ofReal X * ∫⁻ ω in {ω : ℝ | 2 ≤ |ω| * X}, (ENNReal.ofReal (ω ^ 2))⁻¹ ∂μ
        = ∫⁻ ω in {ω : ℝ | 2 ≤ |ω| * X}, ENNReal.ofReal X * (ENNReal.ofReal (ω ^ 2))⁻¹ ∂μ :=
          (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
      _ ≤ ∫⁻ ω in {ω : ℝ | 2 ≤ |ω| * X}, (∫⁻ T in Ioc 0 X, ENNReal.ofReal (response ω T)) ∂μ := by
          refine setLIntegral_mono' (measurableSet_turned X) fun ω (hω : 2 ≤ |ω| * X) => ?_
          have hne : ω ≠ 0 := by rintro rfl; norm_num at hω
          have hp : 0 < ω ^ 2 := by positivity
          have hc : Continuous fun T => response ω T := continuous_response.comp (Continuous.prodMk_right ω)
          rw [← ofReal_integral_eq_lintegral_ofReal (hc.integrableOn_Ioc) (.of_forall fun T => response_nonneg ω T),
            ← intervalIntegral.integral_of_le hX.le, ← ENNReal.ofReal_inv_of_pos hp, ← ENNReal.ofReal_mul hX.le, ← div_eq_mul_inv]
          exact ENNReal.ofReal_le_ofReal (le_integral_response hω)
      _ ≤ ∫⁻ ω, (∫⁻ T in Ioc 0 X, ENNReal.ofReal (response ω T)) ∂μ := setLIntegral_le_lintegral _ _
      _ = ∫⁻ T in Ioc 0 X, decoherence μ T :=
          lintegral_lintegral_swap (f := fun ω T => ENNReal.ofReal (response ω T))
            (ENNReal.measurable_ofReal.comp continuous_response.measurable).aemeasurable
      _ ≤ ∫⁻ _ in Ioc 0 X, B := lintegral_mono fun T => hB T
      _ = ENNReal.ofReal X * B := by rw [setLIntegral_const, Real.volume_Ioc, sub_zero, mul_comm]
  exact (ENNReal.mul_le_mul_iff_right hX0 ENNReal.ofReal_ne_top).1 key

theorem nothing_fixed {B : ℝ≥0∞} (hB' : B ≠ ∞) (hB : ∀ T, decoherence μ T ≤ B) : μ {0} = 0 := by
  by_contra h0
  have h : ∀ n : ℕ, (n : ℝ≥0∞) * μ {0} ≤ B := fun n => by
    refine le_trans ?_ (hB (Real.sqrt n))
    calc (n : ℝ≥0∞) * μ {0} = ∫⁻ ω in {0}, ENNReal.ofReal (response ω (Real.sqrt n)) ∂μ := by
          rw [lintegral_singleton, response_zero, Real.sq_sqrt (Nat.cast_nonneg n), ENNReal.ofReal_natCast]
      _ ≤ _ := setLIntegral_le_lintegral _ _
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_mul_gt h0 hB'
  exact absurd (h n) (not_le.2 hn)

/-- **THEOREM** (when decoherence goes on). It stays bounded for ever exactly when the low-frequency weight is finite. -/
theorem bounded_iff [SFinite μ] : (∃ B ≠ ∞, ∀ T, decoherence μ T ≤ B) ↔ slow μ ≠ ∞ := by
  refine ⟨fun ⟨B, hB', hB⟩ => ?_, fun h => ⟨4 * slow μ, ENNReal.mul_ne_top (by simp) h, decoherence_le_slow⟩⟩
  have h0 := nothing_fixed hB' hB
  let A : ℕ → Set ℝ := fun n => {ω | 2 ≤ |ω| * ((n : ℝ) + 1)}
  have mono : Monotone A := fun m n hmn ω (hω : 2 ≤ |ω| * ((m : ℝ) + 1)) => hω.trans (by gcongr)
  have cover : ({0} : Set ℝ)ᶜ = ⋃ n, A n := by
    ext ω
    simp only [mem_compl_iff, mem_singleton_iff, mem_iUnion, A, mem_ofPred_eq]
    refine ⟨fun hω => ?_, fun ⟨n, hn⟩ h => by rw [h] at hn; norm_num at hn⟩
    obtain ⟨n, hn⟩ := exists_nat_ge (2 / |ω|)
    refine ⟨n, ?_⟩
    rw [div_le_iff₀ (abs_pos.2 hω)] at hn
    nlinarith [abs_nonneg ω]
  have le : slow μ ≤ B := by
    rw [slow, ← lintegral_add_compl _ (measurableSet_singleton (0 : ℝ)), setLIntegral_measure_zero _ _ h0, zero_add, cover,
      setLIntegral_iUnion_of_directed _ (directed_of_isDirected_le mono)]
    exact iSup_le fun n => slow_part_le hB (by positivity)
  exact ne_top_of_le_ne_top hB' le

/-! ## A spectral gap -/

/-- **THEOREM** (a gap stops it). If there is no frequency below `m`, the decoherence never passes `4/m²` of the total coupling. -/
theorem bounded_of_gap {m : ℝ} (hm : 0 < m) (h : μ {ω | |ω| < m} = 0) (T : ℝ) : decoherence μ T ≤ ENNReal.ofReal (4 / m ^ 2) * μ univ := by
  rw [← setLIntegral_const, setLIntegral_univ]
  refine lintegral_mono_ae ?_
  have : ∀ᵐ ω ∂μ, ¬ |ω| < m := by simpa [ae_iff] using h
  filter_upwards [this] with ω hω
  rw [not_lt] at hω
  have hne : ω ≠ 0 := by rintro rfl; simp at hω; linarith
  refine ENNReal.ofReal_le_ofReal ?_
  rw [response_of_ne hne]
  have h2 : m ^ 2 ≤ ω ^ 2 := by rw [← sq_abs ω]; gcongr
  have h3 := Real.sin_sq_le_one (ω * T / 2)
  gcongr
  linarith

/-- A fixed visibility is left, however long the body is held. -/
theorem visibility_of_gap [IsFiniteMeasure μ] {m : ℝ} (hm : 0 < m) (h : μ {ω | |ω| < m} = 0) (T : ℝ) :
    Real.exp (-(2 / m ^ 2 * μ.real univ)) ≤ visibility μ T := by
  have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ univ)) (bounded_of_gap hm h T)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at this
  refine Real.exp_le_exp.2 ?_
  have e : 2 / m ^ 2 * μ.real univ = 4 / m ^ 2 * (μ univ).toReal / 2 := by rw [measureReal_def]; ring
  rw [e]
  linarith

/-- So a decoherence that passes every bound needs arbitrarily low frequencies. -/
theorem needs_slow [IsFiniteMeasure μ] (h : ∀ B ≠ ∞, ∃ T, B < decoherence μ T) {m : ℝ} (hm : 0 < m) : 0 < μ {ω | |ω| < m} := by
  refine pos_iff_ne_zero.2 fun h0 => ?_
  obtain ⟨T, hT⟩ := h _ (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := 4 / m ^ 2)) (measure_ne_top μ univ))
  exact absurd (bounded_of_gap hm h0 T) (not_le.2 hT)

/-! ## No gap -/

/-- An oscillator whose phase has not yet had time to change responds in full, up to `(2/π)²`. -/
theorem le_response {ω T : ℝ} (hT : 0 < T) (h : |ω| ≤ Real.pi / T) : (2 / Real.pi * T) ^ 2 ≤ response ω T := by
  have hπ := Real.pi_pos
  rw [response, mul_comm (2 / Real.pi) T, mul_pow, mul_pow]
  gcongr T ^ 2 * ?_
  rcases eq_or_ne (ω * T / 2) 0 with h0 | h0
  · rw [h0, Real.sinc_zero, one_pow, div_pow, div_le_one (by positivity)]
    nlinarith [Real.pi_gt_three]
  rw [← sq_abs (Real.sinc _), Real.sinc_of_ne_zero h0, abs_div]
  have hx : |ω * T / 2| ≤ Real.pi / 2 := by
    rw [abs_div, abs_mul, abs_of_pos hT, abs_two]
    rw [le_div_iff₀ hT] at h
    linarith
  have := Real.mul_abs_le_abs_sin hx
  exact pow_le_pow_left₀ (by positivity) ((le_div_iff₀ (abs_pos.2 h0)).2 this) 2

/-- **THEOREM** (steady decoherence). If the frequencies below `m` have at least the weight `c m`, for every small `m`, then the decoherence grows
at least as `4c/π` times the time. -/
theorem decoherence_linear {c m₀ : ℝ} (hm₀ : 0 < m₀) (h : ∀ m, 0 < m → m ≤ m₀ → ENNReal.ofReal (c * m) ≤ μ {ω | |ω| ≤ m}) {T : ℝ}
    (hT : Real.pi / m₀ ≤ T) : ENNReal.ofReal (4 * c / Real.pi * T) ≤ decoherence μ T := by
  have hπ := Real.pi_pos
  have hT0 : 0 < T := (div_pos hπ hm₀).trans_le hT
  have hm : Real.pi / T ≤ m₀ := by rwa [div_le_iff₀ hT0, ← div_le_iff₀' hm₀]
  calc ENNReal.ofReal (4 * c / Real.pi * T) = ENNReal.ofReal ((2 / Real.pi * T) ^ 2) * ENNReal.ofReal (c * (Real.pi / T)) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        field_simp
        ring
    _ ≤ ENNReal.ofReal ((2 / Real.pi * T) ^ 2) * μ {ω | |ω| ≤ Real.pi / T} := by gcongr; exact h _ (by positivity) hm
    _ = ∫⁻ _ in {ω | |ω| ≤ Real.pi / T}, ENNReal.ofReal ((2 / Real.pi * T) ^ 2) ∂μ := (setLIntegral_const _ _).symm
    _ ≤ ∫⁻ ω in {ω | |ω| ≤ Real.pi / T}, ENNReal.ofReal (response ω T) ∂μ :=
        setLIntegral_mono' (measurableSet_le (by fun_prop) measurable_const) fun ω hω => ENNReal.ofReal_le_ofReal (le_response hT0 hω)
    _ ≤ decoherence μ T := setLIntegral_le_lintegral _ _

theorem sinh_le_mul_cosh {y : ℝ} (hy : 0 ≤ y) : Real.sinh y ≤ y * Real.cosh y := by
  have hd : ∀ x : ℝ, HasDerivAt (fun x => x * Real.cosh x - Real.sinh x) (x * Real.sinh x) x := fun x => by
    have := ((hasDerivAt_id x).mul (Real.hasDerivAt_cosh x)).sub (Real.hasDerivAt_sinh x)
    refine this.congr_deriv ?_
    simp only [id]
    ring
  have mono : MonotoneOn (fun x => x * Real.cosh x - Real.sinh x) (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) (fun x _ => (hd x).continuousAt.continuousWithinAt)
      (fun x _ => (hd x).differentiableAt.differentiableWithinAt) fun x hx => by
        rw [interior_Ici] at hx
        rw [(hd x).deriv]
        exact mul_nonneg (le_of_lt hx) (Real.sinh_nonneg_iff.2 (le_of_lt hx))
  have := mono (mem_Ici.2 le_rfl) (mem_Ici.2 hy) hy
  simp only [zero_mul, Real.sinh_zero, sub_zero] at this
  linarith

/-- The spectral density of a horizon with friction `γ`, at the temperature `ħκ/2π`, up to the frequency `m₀`. -/
def friction (γ κ m₀ : ℝ) : Measure ℝ :=
  (volume.restrict (Ioc 0 m₀)).withDensity fun ω =>
    ENNReal.ofReal (γ * (ω * (Real.cosh (Real.pi * ω / κ) / Real.sinh (Real.pi * ω / κ))))

/-- However low the frequency, the thermal factor keeps up the spectral density. -/
theorem thermal_strength {κ ω : ℝ} (hκ : 0 < κ) (hω : 0 < ω) :
    κ / Real.pi ≤ ω * (Real.cosh (Real.pi * ω / κ) / Real.sinh (Real.pi * ω / κ)) := by
  have hπ := Real.pi_pos
  have hy : 0 < Real.pi * ω / κ := by positivity
  have hs := Real.sinh_pos_iff.2 hy
  rw [← mul_div_assoc, div_le_div_iff₀ hπ hs]
  have := sinh_le_mul_cosh hy.le
  calc κ * Real.sinh (Real.pi * ω / κ) ≤ κ * (Real.pi * ω / κ * Real.cosh (Real.pi * ω / κ)) := by gcongr
    _ = ω * Real.cosh (Real.pi * ω / κ) * Real.pi := by field_simp

/-- **THEOREM** (a warm horizon goes on decohering). The decoherence grows at least as `4γκ/π²` times the time: friction times temperature. -/
theorem thermal_decoherence {γ κ m₀ : ℝ} (hγ : 0 ≤ γ) (hκ : 0 < κ) (hm₀ : 0 < m₀) {T : ℝ} (hT : Real.pi / m₀ ≤ T) :
    ENNReal.ofReal (4 * γ * κ / Real.pi ^ 2 * T) ≤ decoherence (friction γ κ m₀) T := by
  have hπ := Real.pi_pos
  have key := decoherence_linear (μ := friction γ κ m₀) (c := γ * (κ / Real.pi)) hm₀ (fun m hm hle => ?_) hT
  · convert key using 2
    field_simp
  have ms : MeasurableSet {ω : ℝ | |ω| ≤ m} := measurableSet_le (by fun_prop) measurable_const
  rw [friction, withDensity_apply _ ms, Measure.restrict_restrict ms]
  have sub : Ioc 0 m ⊆ {ω : ℝ | |ω| ≤ m} ∩ Ioc 0 m₀ := fun ω hω =>
    ⟨by rw [mem_ofPred_eq, abs_of_pos hω.1]; exact hω.2, hω.1, hω.2.trans hle⟩
  refine le_trans ?_ (lintegral_mono_set sub)
  calc ENNReal.ofReal (γ * (κ / Real.pi) * m) = ∫⁻ _ in Ioc 0 m, ENNReal.ofReal (γ * (κ / Real.pi)) := by
        rw [setLIntegral_const, Real.volume_Ioc, sub_zero, ENNReal.ofReal_mul (by positivity)]
    _ ≤ _ := setLIntegral_mono' measurableSet_Ioc fun ω hω =>
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (thermal_strength hκ hω.1) hγ)

/-! ## Finitely many oscillators -/

/-- Finitely many oscillators, at the frequencies `r` with the couplings `g`. -/
def finitelyMany {ι : Type*} [Fintype ι] (r : ι → ℝ) (g : ι → ℝ≥0) : Measure ℝ := ∑ i, (g i : ℝ≥0∞) • Measure.dirac (r i)

theorem decoherence_few {ι : Type*} [Fintype ι] (r : ι → ℝ) (g : ι → ℝ≥0) (T : ℝ) :
    decoherence (finitelyMany r g) T = ENNReal.ofReal (∑ i, g i * response (r i) T) := by
  have h0 : ∀ i ∈ Finset.univ, 0 ≤ (g i : ℝ) * response (r i) T := fun i _ => mul_nonneg (g i).2 (response_nonneg _ _)
  rw [decoherence, finitelyMany, lintegral_finsetSum_measure, ENNReal.ofReal_sum_of_nonneg h0]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul, ENNReal.ofReal_mul (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal]

/-- **THEOREM** (with finitely many oscillators the coherence revives). As late as we like, the decoherence is as small as we like. -/
theorem revival {ι : Type*} [Fintype ι] {r : ι → ℝ} (hr : ∀ i, r i ≠ 0) (g : ι → ℝ≥0) {ε : ℝ} (hε : 0 < ε) (X : ℝ) :
    ∃ T > X, decoherence (finitelyMany r g) T < ENNReal.ofReal ε := by
  let F : (ι → ModePhase) → ℝ := fun θ => ∑ i, g i * (‖(AddCircle.toCircle (θ i) : ℂ) - 1‖ ^ 2 / r i ^ 2)
  have hF : Continuous F := continuous_finsetSum _ fun i _ => continuous_const.mul
    (((((continuous_subtype_val.comp AddCircle.continuous_toCircle).comp (continuous_apply i)).sub continuous_const).norm.pow 2).div_const _)
  have hF0 : F 0 = 0 := by simp [F]
  have near : ∀ᶠ θ in 𝓝 (0 : ι → ModePhase), F θ < ε := hF.continuousAt.eventually_lt continuousAt_const (by rwa [hF0])
  let x : ι → ModePhase := fun i => (r i : ModePhase)
  have often : ∃ᶠ n : ℕ in atTop, F (n • x) < ε := (mapClusterPt_zero_atTop_nsmul x).frequently near
  obtain ⟨n, hn, hnX⟩ := (often.and_eventually (eventually_gt_atTop ⌈X⌉₊)).exists
  refine ⟨n, (Nat.le_ceil X).trans_lt (Nat.cast_lt.2 hnX), ?_⟩
  rw [decoherence_few, ENNReal.ofReal_lt_ofReal_iff hε]
  convert hn using 1
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  have e : (n • x) i = ((r i * n : ℝ) : ModePhase) := by
    simp only [Pi.smul_apply, x, ← AddCircle.coe_nsmul, nsmul_eq_mul, mul_comm]
  have e2 : (AddCircle.toCircle ((r i * n : ℝ) : ModePhase) : ℂ) = Complex.exp (Complex.I * ((r i * n : ℝ) : ℂ)) := by
    rw [AddCircle.toCircle_apply_mk, Circle.coe_exp]
    congr 1
    have := Real.pi_pos.ne'
    push_cast
    field_simp
  rw [e, e2, Complex.norm_exp_I_mul_ofReal_sub_one, response_of_ne (hr i), Real.norm_eq_abs, sq_abs]
  ring

/-! ## Area quantisation -/

/-- If area comes in quanta of size `a`, energy `ħω` that adds area by the first law adds at least one of them. So `ω` has a lower bound. -/
theorem area_quantum_gap {G ħ κ a ω : ℝ} (hG : 0 < G) (hħ : 0 < ħ) (hκ : 0 < κ) (h : a ≤ 8 * Real.pi * G * (ħ * ω) / κ) :
    κ * a / (8 * Real.pi * G * ħ) ≤ ω := by
  have hπ := Real.pi_pos
  rw [le_div_iff₀ hκ] at h
  rw [div_le_iff₀ (by positivity)]
  linarith

/-- **THEOREM** (area quantisation stops the decoherence). -/
theorem area_quantum_bounded {G ħ κ a : ℝ} (hG : 0 < G) (hħ : 0 < ħ) (hκ : 0 < κ) (ha : 0 < a)
    (pieces : ∀ᵐ ω ∂μ, a ≤ 8 * Real.pi * G * (ħ * |ω|) / κ) (T : ℝ) :
    decoherence μ T ≤ ENNReal.ofReal (4 / (κ * a / (8 * Real.pi * G * ħ)) ^ 2) * μ univ := by
  have hπ := Real.pi_pos
  refine bounded_of_gap (by positivity) ?_ T
  have : ∀ᵐ ω ∂μ, ¬ |ω| < κ * a / (8 * Real.pi * G * ħ) := pieces.mono fun ω h => not_lt.2 (area_quantum_gap hG hħ hκ h)
  simpa [ae_iff] using this

/-! ## The whole -/

/-- The difference of two levels. -/
def rate (m n : ℕ) : ℝ := Real.log m - Real.log n

/-- **An observable oscillates at the difference of two levels.** One level by itself is stationary. -/
theorem observed_frequency {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (t : ℝ) (θ : State) :
    level m (flow t + θ) * conj (level n (flow t + θ)) = Complex.exp (t * rate m n * Complex.I) * (level m θ * conj (level n θ)) := by
  rw [level_add, level_add, level_flow hm, level_flow hn, map_mul, ← Complex.exp_conj]
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  rw [show ((t : ℂ) * rate m n * Complex.I) = t * Real.log m * Complex.I + t * Real.log n * -Complex.I by
    rw [rate]; push_cast; ring, Complex.exp_add]
  ring

/-- **THEOREM** (one mode has a gap). An observable of the mode `p` is constant, or oscillates at the frequency `log 2` or above. -/
theorem one_mode_gap {p : ℕ} (hp : p.Prime) (a b : ℕ) : rate (p ^ a) (p ^ b) = 0 ∨ Real.log 2 ≤ |rate (p ^ a) (p ^ b)| := by
  have e : rate (p ^ a) (p ^ b) = ((a : ℤ) - b : ℤ) * Real.log p := by
    rw [rate, Nat.cast_pow, Nat.cast_pow, Real.log_pow, Real.log_pow]; push_cast; ring
  rcases eq_or_ne ((a : ℤ) - b) 0 with h | h
  · left; rw [e, h]; simp
  right
  have hl : Real.log 2 ≤ Real.log p := Real.log_le_log two_pos (by exact_mod_cast hp.two_le)
  have h1 : (1 : ℝ) ≤ |(((a : ℤ) - b : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs h
  have h2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [e, abs_mul, abs_of_nonneg (h2.le.trans hl)]
  nlinarith

/-- **THEOREM** (coupled to one mode at a time, a horizon stops decohering). However many modes there are, if the total coupling is finite. The
constant part is left out, since it is a record already. -/
theorem single_modes_bounded (still : μ {0} = 0) (one : ∀ᵐ ω ∂μ, ∃ p a b : ℕ, p.Prime ∧ ω = rate (p ^ a) (p ^ b)) (T : ℝ) :
    decoherence μ T ≤ ENNReal.ofReal (4 / Real.log 2 ^ 2) * μ univ := by
  refine bounded_of_gap (Real.log_pos one_lt_two) ?_ T
  have h0 : ∀ᵐ ω ∂μ, ω ≠ 0 := by simpa [ae_iff] using still
  have : ∀ᵐ ω ∂μ, ¬ |ω| < Real.log 2 := by
    filter_upwards [one, h0] with ω ⟨p, a, b, hp, e⟩ hne
    exact not_lt.2 (e ▸ (one_mode_gap hp a b).resolve_left (e ▸ hne))
  simpa [ae_iff] using this

theorem irrational_ratio {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) : Irrational (Real.log p / Real.log q) := by
  have hlq : Real.log q ≠ 0 := (Real.log_pos (by exact_mod_cast hq.one_lt)).ne'
  rintro ⟨x, hx⟩
  rw [eq_div_iff hlq] at hx
  let P : Fin 2 → Nat.Primes := ![⟨p, hp⟩, ⟨q, hq⟩]
  have hP : Function.Injective P := by
    intro i j h
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd (congrArg Subtype.val h) hpq
    · exact absurd (congrArg Subtype.val h).symm hpq
    · rfl
  have li := Fintype.linearIndependent_iff.1 (log_independent.comp P hP) ![1, -x] (by
    simp only [Fin.sum_univ_two, Function.comp, P, Matrix.cons_val_zero, Matrix.cons_val_one, Rat.smul_def]
    push_cast
    linarith) 0
  simp at li

/-- **THEOREM** (two modes jointly have no gap). Their joint observables have frequencies as low as we like. -/
theorem two_modes_gapless {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) {ε : ℝ} (hε : 0 < ε) :
    ∃ a b c d : ℕ, 0 < rate (p ^ a * q ^ b) (p ^ c * q ^ d) ∧ rate (p ^ a * q ^ b) (p ^ c * q ^ d) < ε := by
  have dense := dense_addSubgroupClosure_pair_iff.2 (irrational_ratio hp hq hpq)
  obtain ⟨x, hx, hxε⟩ := dense.exists_between hε
  obtain ⟨i, j, rfl⟩ := AddSubgroup.mem_closure_pair.1 hx
  have key : rate (p ^ i.toNat * q ^ j.toNat) (p ^ (-i).toNat * q ^ (-j).toNat) = i • Real.log p + j • Real.log q := by
    have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne_zero
    have hi : (i : ℝ) = i.toNat - (-i).toNat := by exact_mod_cast (Int.toNat_sub_toNat_neg i).symm
    have hj : (j : ℝ) = j.toNat - (-j).toNat := by exact_mod_cast (Int.toNat_sub_toNat_neg j).symm
    rw [rate]
    push_cast
    rw [Real.log_mul (pow_ne_zero _ hp0) (pow_ne_zero _ hq0), Real.log_mul (pow_ne_zero _ hp0) (pow_ne_zero _ hq0)]
    simp only [Real.log_pow, zsmul_eq_mul]
    rw [hi, hj]
    ring
  exact ⟨_, _, _, _, key ▸ hxε.1, key ▸ hxε.2⟩

/-- **THEOREM** (coupled jointly, two modes can go on decohering). With some couplings of finite total, to joint observables of two modes that are
not constant, the decoherence passes every bound. -/
theorem two_modes_unbounded {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ μ {0} = 0 ∧ (∀ᵐ ω ∂μ, ∃ a b c d : ℕ, ω = rate (p ^ a * q ^ b) (p ^ c * q ^ d)) ∧
      ∀ B ≠ ∞, ∃ T, B < decoherence μ T := by
  choose a b c d pos small using fun n : ℕ => two_modes_gapless hp hq hpq (ε := (1 / 2) ^ n) (by positivity)
  let r : ℕ → ℝ := fun n => rate (p ^ a n * q ^ b n) (p ^ c n * q ^ d n)
  let μ : Measure ℝ := Measure.sum fun n => ENNReal.ofReal (r n ^ 2) • Measure.dirac (r n)
  have fin : IsFiniteMeasure μ := ⟨by
    rw [Measure.sum_apply _ MeasurableSet.univ]
    simp only [smul_apply, measure_univ, smul_eq_mul, mul_one]
    calc ∑' n, ENNReal.ofReal (r n ^ 2) ≤ ∑' n : ℕ, ENNReal.ofReal ((1 / 2) ^ n) := tsum_le_tsum fun n => by
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 : r n ≤ 1 := (small n).le.trans (pow_le_one₀ (by norm_num) (by norm_num))
          have h2 : 0 < r n := pos n
          have h3 : r n < (1 / 2) ^ n := small n
          nlinarith
      _ = ENNReal.ofReal (∑' n : ℕ, (1 / 2 : ℝ) ^ n) := (ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity)
          (summable_geometric_of_lt_one (by norm_num) (by norm_num))).symm
      _ < ∞ := ENNReal.ofReal_lt_top⟩
  have all : ∀ P : ℝ → Prop, MeasurableSet {ω | P ω} → (∀ n, P (r n)) → ∀ᵐ ω ∂μ, P ω := fun P mP h => by
    rw [Measure.ae_sum_iff' mP]
    exact fun n => Measure.ae_smul_measure ((ae_dirac_iff mP).2 (h n)) _
  refine ⟨μ, fin, ?_, ?_, fun B hB => ?_⟩
  · have := all (fun ω => ω ≠ 0) (measurableSet_singleton 0).compl fun n => (pos n).ne'
    simpa [ae_iff] using this
  · refine all _ ?_ fun n => ⟨a n, b n, c n, d n, rfl⟩
    refine Set.Countable.measurableSet ?_
    have : {ω | ∃ a b c d : ℕ, ω = rate (p ^ a * q ^ b) (p ^ c * q ^ d)} ⊆
        range fun x : ℕ × ℕ × ℕ × ℕ => rate (p ^ x.1 * q ^ x.2.1) (p ^ x.2.2.1 * q ^ x.2.2.2) :=
      fun ω ⟨a, b, c, d, h⟩ => ⟨(a, b, c, d), h.symm⟩
    exact (countable_range _).mono this
  · by_contra hno
    push Not at hno
    refine bounded_iff.1 ⟨B, hB, hno⟩ ?_
    rw [slow, lintegral_sum_measure]
    have : ∀ n, ∫⁻ ω, (ENNReal.ofReal (ω ^ 2))⁻¹ ∂(ENNReal.ofReal (r n ^ 2) • Measure.dirac (r n)) = 1 := fun n => by
      have h : 0 < r n ^ 2 := pow_pos (pos n) 2
      rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul,
        ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.2 h).ne' ENNReal.ofReal_ne_top]
    simp only [this]
    exact ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero

/-! ## Why the coupling is joint -/

/-- The energy flux at `t`, as an observable of the whole: each pair of levels contributes at the difference of their energies. -/
def flux (c : ℕ × ℕ → ℂ) (t : ℝ) : ℂ := ∑' x, c x * Complex.exp (rate x.1 x.2 * Complex.I * t)

/-- The constant part. -/
def steadyFlux (c : ℕ × ℕ → ℂ) : ℂ := ∑' x, if rate x.1 x.2 = 0 then c x else 0

/-- All the amplitudes together. -/
def total (c : ℕ × ℕ → ℂ) : ℝ := ∑' x, ‖c x‖

/-- The horizon couples to one mode at a time: each term is an observable of a single mode. -/
def SingleModes (c : ℕ × ℕ → ℂ) : Prop := ∀ x, c x ≠ 0 → ∃ p a b : ℕ, p.Prime ∧ rate x.1 x.2 = rate (p ^ a) (p ^ b)

variable {c : ℕ × ℕ → ℂ}

theorem norm_turn (ω t : ℝ) : ‖Complex.exp (ω * Complex.I * t)‖ = 1 := by
  rw [show (ω : ℂ) * Complex.I * t = (ω * t : ℝ) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]

/-- One term, over a stretch: it is constant, or it comes to at most `2 / m`. -/
theorem stretch {ω m : ℝ} (hm : 0 < m) (h : ω = 0 ∨ m ≤ |ω|) (s T : ℝ) :
    ‖(∫ t in s..s + T, Complex.exp (ω * Complex.I * t)) - if ω = 0 then (T : ℂ) else 0‖ ≤ 2 / m := by
  rcases eq_or_ne ω 0 with rfl | h0
  · simp; positivity
  have hω : (ω : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by exact_mod_cast h0) Complex.I_ne_zero
  rw [ite_eq_right h0, sub_zero, integral_exp_mul_complex hω, norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  gcongr
  · exact (norm_sub_le _ _).trans (by rw [norm_turn, norm_turn]; norm_num)
  · exact h.resolve_left h0

/-- One term of the flux. -/
def term (c : ℕ × ℕ → ℂ) (x : ℕ × ℕ) (t : ℝ) : ℂ := c x * Complex.exp (rate x.1 x.2 * Complex.I * t)

theorem norm_term (x : ℕ × ℕ) (t : ℝ) : ‖term c x t‖ = ‖c x‖ := by rw [term, norm_mul, norm_turn, mul_one]

theorem term_even {m : ℝ} (hm : 0 < m) (x : ℕ × ℕ) (h : c x ≠ 0 → rate x.1 x.2 = 0 ∨ m ≤ |rate x.1 x.2|) (s T : ℝ) :
    ‖(∫ t in s..s + T, term c x t) - T * (if rate x.1 x.2 = 0 then c x else 0)‖ ≤ ‖c x‖ * (2 / m) := by
  by_cases hx : c x = 0
  · simp [term, hx]
  have e : (∫ t in s..s + T, term c x t) - T * (if rate x.1 x.2 = 0 then c x else 0) =
      c x * ((∫ t in s..s + T, Complex.exp (rate x.1 x.2 * Complex.I * t)) - if rate x.1 x.2 = 0 then (T : ℂ) else 0) := by
    simp only [term]
    rw [intervalIntegral.integral_const_mul]
    split_ifs <;> ring
  rw [e, norm_mul]
  exact mul_le_mul_of_nonneg_left (stretch hm (h hx) s T) (norm_nonneg _)

/-- **THEOREM** (evenly). If there is no frequency below `m`, what crosses in a stretch `T` is `T` times the constant part, to within `2 * total /
m`, wherever the stretch is. -/
theorem even_of_gap (hc : Summable fun x => ‖c x‖) {m : ℝ} (hm : 0 < m) (h : ∀ x, c x ≠ 0 → rate x.1 x.2 = 0 ∨ m ≤ |rate x.1 x.2|) (s T : ℝ) :
    ‖(∫ t in s..s + T, flux c t) - T * steadyFlux c‖ ≤ 2 * total c / m := by
  have ct : ∀ x, Continuous (term c x) := fun x => by unfold term; fun_prop
  have pt : ∀ t, HasSum (fun x => term c x t) (flux c t) := fun t => (Summable.of_norm (hc.congr fun x => (norm_term x t).symm)).hasSum
  have e : HasSum (fun x => ∫ t in s..s + T, term c x t) (∫ t in s..s + T, flux c t) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence (fun x _ => ‖c x‖) (fun x => (ct x).aestronglyMeasurable) ?_ ?_ ?_ ?_
    · exact fun x => .of_forall fun t _ => (norm_term x t).le
    · exact .of_forall fun _ _ => hc
    · exact intervalIntegrable_const
    · exact .of_forall fun t _ => pt t
  have hs : Summable fun x : ℕ × ℕ => if rate x.1 x.2 = 0 then c x else 0 := Summable.of_norm_bounded hc fun x => by split_ifs <;> simp
  have e' : HasSum (fun x : ℕ × ℕ => (T : ℂ) * if rate x.1 x.2 = 0 then c x else 0) (T * steadyFlux c) := hs.hasSum.mul_left _
  have g : HasSum (fun x => ‖c x‖ * (2 / m)) (total c * (2 / m)) := hc.hasSum.mul_right _
  exact ((e.sub e').norm_le_of_bounded g fun x => term_even hm x (h x) s T).trans_eq (by ring)

/-- **THEOREM** (one mode at a time). The flux from single modes is even, for ever. -/
theorem single_modes_even (hc : Summable fun x => ‖c x‖) (one : SingleModes c) (s T : ℝ) :
    ‖(∫ t in s..s + T, flux c t) - T * steadyFlux c‖ ≤ 2 * total c / Real.log 2 :=
  even_of_gap hc (Real.log_pos one_lt_two) (fun x hx => by
    obtain ⟨p, a, b, hp, e⟩ := one x hx
    exact e ▸ one_mode_gap hp a b) s T

/-- **THEOREM** (no long quiet). If at most `ε` crosses in some stretch `T`, then `T` times the constant part is at most `ε + 2 * total / log 2`. -/
theorem no_long_quiet (hc : Summable fun x => ‖c x‖) (one : SingleModes c) {s T ε : ℝ} (hT : 0 ≤ T) (quiet : ‖∫ t in s..s + T, flux c t‖ ≤ ε) :
    T * ‖steadyFlux c‖ ≤ ε + 2 * total c / Real.log 2 := by
  have h := single_modes_even hc one s T
  have := norm_sub_norm_le ((T : ℂ) * steadyFlux c) (∫ t in s..s + T, flux c t)
  rw [norm_sub_rev, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hT] at this
  linarith

/-- A superposition of two levels, `m` and `n`, and the lowest level by itself. -/
def pair (m n : ℕ) : ℕ × ℕ → ℂ := fun x => if x = (1, 1) then 1 else if x = (m, n) then 1 / 2 else if x = (n, m) then 1 / 2 else 0
theorem hasSum_pair {E : Type*} [AddCommMonoid E] [TopologicalSpace E] {m n : ℕ} (h1 : 1 < m) (hmn : m ≠ n) (g : ℕ × ℕ → ℂ → E)
    (g0 : ∀ x, g x 0 = 0) :
    HasSum (fun x => g x (pair m n x)) (g (1, 1) 1 + g (m, n) (1 / 2) + g (n, m) (1 / 2)) := by
  have a : ((1, 1) : ℕ × ℕ) ≠ (m, n) := by simp; omega
  have b : ((1, 1) : ℕ × ℕ) ≠ (n, m) := by simp; omega
  have d : (m, n) ≠ (n, m) := by simp [hmn]
  have : HasSum (fun x => g x (pair m n x)) (∑ x ∈ {(1, 1), (m, n), (n, m)}, g x (pair m n x)) := hasSum_sum_of_ne_finset_zero fun x hx => by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    simp [pair, hx.1, hx.2.1, hx.2.2, g0]
  rw [Finset.sum_insert (by simp [a, b]), Finset.sum_pair d, ← add_assoc] at this
  simpa [pair, a.symm, b.symm, d.symm] using this

/-- **THEOREM** (jointly). For any two primes, a stretch as long as we like in which as little crosses as we like: the flux is never negative, its
constant part is `1`, and the amplitudes add up to `2`. -/
theorem two_modes_quiet {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) {T ε : ℝ} (hT : 0 < T) (hε : 0 < ε) :
    ∃ (c : ℕ × ℕ → ℂ) (f : ℝ → ℝ), Summable (fun x => ‖c x‖) ∧ (∀ t, flux c t = f t) ∧ (∀ t, 0 ≤ f t) ∧ steadyFlux c = 1 ∧ total c = 2 ∧
      ∃ s, ‖∫ t in s..s + T, flux c t‖ ≤ ε := by
  obtain ⟨a, b, i, j, h0, hδ⟩ := two_modes_gapless hp hq hpq (ε := √(ε / T) / T) (by positivity)
  set m := p ^ a * q ^ b
  set n := p ^ i * q ^ j
  set ω := rate m n with hω
  have hn : 0 < n := Nat.mul_pos (pow_pos hp.pos _) (pow_pos hq.pos _)
  have hmn : n < m := by
    have : Real.log n < Real.log m := by rw [hω, rate] at h0; linarith
    exact_mod_cast (Real.log_lt_log_iff (by exact_mod_cast hn) (by exact_mod_cast Nat.mul_pos (pow_pos hp.pos _) (pow_pos hq.pos _))).1 this
  have h1 : 1 < m := by omega
  have r11 : rate 1 1 = 0 := sub_self _
  have rnm : rate n m = -ω := by rw [hω, rate, rate]; ring
  have fl : ∀ t, flux (pair m n) t = ((1 + Real.cos (ω * t) : ℝ) : ℂ) := fun t => by
    refine (hasSum_pair h1 hmn.ne' (fun x z => z * Complex.exp (rate x.1 x.2 * Complex.I * t)) (by simp)).tsum_eq.trans ?_
    simp only [r11, rnm, ← hω]
    push_cast
    rw [Complex.cos]
    simp only [zero_mul, Complex.exp_zero]
    rw [show (ω : ℂ) * Complex.I * t = ω * t * Complex.I by ring, show -(ω : ℂ) * Complex.I * t = -(ω * t) * Complex.I by ring]
    ring
  refine ⟨pair m n, fun t => 1 + Real.cos (ω * t), (hasSum_pair h1 hmn.ne' (fun _ z => ‖z‖) (by simp)).summable, fl,
    fun t => by linarith [Real.neg_one_le_cos (ω * t)], ?_, ?_, Real.pi / ω, ?_⟩
  · refine (hasSum_pair h1 hmn.ne' (fun x z => if rate x.1 x.2 = 0 then z else 0) (by simp)).tsum_eq.trans ?_
    simp [r11, rnm, ← hω, h0.ne']
  · refine (hasSum_pair h1 hmn.ne' (fun _ z => ‖z‖) (by simp)).tsum_eq.trans ?_
    norm_num
  · have hωT : (ω * T) ^ 2 ≤ ε / T := by
      rw [← Real.sq_sqrt (by positivity : 0 ≤ ε / T)]
      exact pow_le_pow_left₀ (by positivity) ((lt_div_iff₀ hT).1 hδ).le 2
    have b : ∀ t ∈ Set.uIoc (Real.pi / ω) (Real.pi / ω + T), ‖flux (pair m n) t‖ ≤ ε / T := fun t ht => by
      rw [Set.uIoc_of_le (by linarith)] at ht
      have e : ω * t = ω * (t - Real.pi / ω) + Real.pi := by field_simp; ring
      rw [fl, Complex.norm_real, Real.norm_eq_abs, e, Real.cos_add_pi, abs_of_nonneg (by linarith [Real.cos_le_one (ω * (t - Real.pi / ω))])]
      have := Real.one_sub_sq_div_two_le_cos (x := ω * (t - Real.pi / ω))
      have : (ω * (t - Real.pi / ω)) ^ 2 ≤ (ω * T) ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg h0.le (by linarith [ht.1])) (mul_le_mul_of_nonneg_left (by linarith [ht.2]) h0.le) 2
      nlinarith [sq_nonneg (ω * T)]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const b).trans_eq ?_
    rw [add_sub_cancel_left, abs_of_pos hT, div_mul_cancel₀ _ hT.ne']

/-- **THEOREM** (so the coupling is joint). A horizon that can be as quiet as we like for as long as we like, always with one constant part that is
not zero and amplitudes within one total, does not always couple to one mode at a time. -/
theorem quiet_needs_coherence {r B : ℝ} (hr : 0 < r) (C : Set (ℕ × ℕ → ℂ))
    (hC : ∀ c ∈ C, Summable (fun x => ‖c x‖) ∧ ‖steadyFlux c‖ = r ∧ total c ≤ B)
    (lulls : ∀ T > 0, ∃ c ∈ C, ∃ s, ‖∫ t in s..s + T, flux c t‖ ≤ 1) : ∃ c ∈ C, ¬ SingleModes c := by
  by_contra! one
  have hB : 0 ≤ B := by
    obtain ⟨c, hc, -⟩ := lulls 1 one_pos
    exact (tsum_nonneg fun _ => norm_nonneg _).trans (hC c hc).2.2
  have l2 := Real.log_pos one_lt_two
  obtain ⟨c, hc, s, q⟩ := lulls ((2 + 2 * B / Real.log 2) / r) (by positivity)
  have h := no_long_quiet (hC c hc).1 (one c hc) (by positivity) q
  rw [(hC c hc).2.1, div_mul_cancel₀ _ hr.ne'] at h
  have : 2 * total c / Real.log 2 ≤ 2 * B / Real.log 2 := by gcongr; exact (hC c hc).2.2
  linarith

end

end DimensionalUnification.HorizonDecoherence

#print axioms DimensionalUnification.HorizonDecoherence.bounded_iff
#print axioms DimensionalUnification.HorizonDecoherence.visibility_of_gap
#print axioms DimensionalUnification.HorizonDecoherence.decoherence_linear
#print axioms DimensionalUnification.HorizonDecoherence.thermal_decoherence
#print axioms DimensionalUnification.HorizonDecoherence.revival
#print axioms DimensionalUnification.HorizonDecoherence.area_quantum_bounded
#print axioms DimensionalUnification.HorizonDecoherence.observed_frequency
#print axioms DimensionalUnification.HorizonDecoherence.single_modes_bounded
#print axioms DimensionalUnification.HorizonDecoherence.two_modes_gapless
#print axioms DimensionalUnification.HorizonDecoherence.two_modes_unbounded
#print axioms DimensionalUnification.HorizonDecoherence.single_modes_even
#print axioms DimensionalUnification.HorizonDecoherence.no_long_quiet
#print axioms DimensionalUnification.HorizonDecoherence.two_modes_quiet
#print axioms DimensionalUnification.HorizonDecoherence.quiet_needs_coherence
