import DimensionalUnification.Hangs.HorizonDecoherence
import DimensionalUnification.Hangs.Temperature
import Mathlib.NumberTheory.LSeries.Nonvanishing

/-!
# Decoherence by a horizon that couples to the levels of the whole jointly

`HorizonDecoherence`: with a finite total coupling, a horizon that goes on decohering a body must couple to modes jointly. `Temperature`: a horizon
is at the whole's own temperature, `β = 1`. Here it couples to all the levels jointly, in the thermal state at `β`, and the decoherence is worked
out exactly.

Let the level `n` have the Boltzmann weight `n^{-β}/ζ(β)`. The transition between the levels `m` and `n` has the frequency `log m - log n`, and we
take its strength to be the product of their weights.
* `decoherence_eq`: **the exact decoherence.** After a time `T` it is `2 ∫₀ᵀ (T - u) (|ζ(β + iu)|²/ζ(β)² - ζ(2β)/ζ(β)²) du`. The last term removes
  the constant part.
* `unbounded_iff`: **at which temperatures it goes on.** For `β > 1`, the decoherence passes every bound exactly when `β ≤ 3/2`.
* `own_rate`: **steady at its own temperature.** As `β` comes down to `1`, the decoherence divided by `β - 1` goes to `π T`, for every `T`. So it is
  in proportion to the time. It is the pole of `ζ` that makes it so.
* `mode_is_area_quantum`: **one mode alone looks like quantised area.** At a horizon, the lowest frequency of the mode `p` is the one that area in
  quanta of `4 log p` Planck areas would allow.

**What this says.** With these strengths the steady decoherence at a warm horizon has its shape from the levels of the whole. No friction is put in.
Its size is not given: the total strength is not known. With that fixed, the rate goes to zero as `β - 1`, which is one over the mean energy of the
whole, nearly.

**The order of the limits.** In `own_rate` the time is fixed while `β` comes down to `1`. At a fixed `β` between `1` and `3/2` the decoherence
passes every bound, but at long times it grows as `T^(3 - 2β)`, more slowly than the time.

**What is known already.** That `|ζ(β + iu)|²` is the spectral form factor of the levels `log n`, and that the normal modes of a black hole are
linked to such levels: Basu, Das and Krishnan (arXiv:2505.00528). Area quanta of `4 log k`: Bekenstein and Mukhanov (arXiv:gr-qc/9505012), and `k =
3`, Hod (arXiv:gr-qc/9812002).

**What is taken.** All that `HorizonDecoherence` takes. That the strength of a transition is the product of the two weights. That is its squared
amplitude in the observable, if the observable is quadratic in the state. **The result depends on this.** With one weight in place of the product,
on neighbouring levels, the decoherence would be steady at `β = 2`. `HorizonFriction` puts a standard rule in its place, and then the rate does not
vanish. In `mode_is_area_quantum`, that energy is counted in units of the temperature `ħκ/2π`, as in `Temperature`.

**What is not shown.** That a horizon couples to the levels in this way. At `β = 1` itself there is no state, only the approach. Worked out by hand
and not proved here: the growth as `T^(3 - 2β)`; the mean energy; the case of one weight, `β = 2`; and that the spectral density becomes flat. That
of friction at a temperature is flat only at low frequency, below `κ`. So the two agree at long times and not at short ones.
-/

namespace DimensionalUnification.HorizonZeta

open MeasureTheory Filter Topology Set
open DimensionalUnification.HorizonDecoherence DimensionalUnification.Temperature
open scoped ENNReal ComplexConjugate

noncomputable section

variable {β : ℝ}

/-! ## The strengths -/

/-- The Boltzmann weight of the level `n`. -/
def share (β : ℝ) (n : ℕ) : ℝ := weight β n / partition β

theorem partition_pos (h : 1 < β) : 0 < partition β := one_pos.trans_le (one_le_partition h)

theorem share_nonneg (h : 1 < β) (n : ℕ) : 0 ≤ share β n := div_nonneg (weight_nonneg β n) (partition_pos h).le

theorem share_zero (h : 1 < β) : share β 0 = 0 := by
  rw [share, weight, Nat.cast_zero, Real.zero_rpow (by linarith), zero_div]

theorem hasSum_share (h : 1 < β) : HasSum (share β) 1 := by
  have := (hot_iff.2 h).hasSum.div_const (partition β)
  rwa [← partition, div_self (partition_pos h).ne'] at this

/-- The strength of the transition between two levels. The constant part has none. -/
def strength (β : ℝ) (x : ℕ × ℕ) : ℝ := if x.1 = x.2 then 0 else share β x.1 * share β x.2

theorem strength_nonneg (h : 1 < β) (x : ℕ × ℕ) : 0 ≤ strength β x := by
  unfold strength; split_ifs
  exacts [le_rfl, mul_nonneg (share_nonneg h _) (share_nonneg h _)]

/-- The spectral density of the whole in its thermal state at `β`, with all its levels coupled jointly. -/
def transitions (β : ℝ) : Measure ℝ := Measure.sum fun x : ℕ × ℕ => ENNReal.ofReal (strength β x) • Measure.dirac (rate x.1 x.2)

theorem summable_pairs (h : 1 < β) : Summable fun x : ℕ × ℕ => share β x.1 * share β x.2 :=
  (hasSum_share h).summable.mul_of_nonneg (hasSum_share h).summable (share_nonneg h) (share_nonneg h)

theorem strength_le (h : 1 < β) (x : ℕ × ℕ) : strength β x ≤ share β x.1 * share β x.2 := by
  unfold strength; split_ifs
  exacts [mul_nonneg (share_nonneg h _) (share_nonneg h _), le_rfl]

theorem summable_strength (h : 1 < β) : Summable (strength β) :=
  (summable_pairs h).of_nonneg_of_le (strength_nonneg h) (strength_le h)

theorem lintegral_transitions (f : ℝ → ℝ≥0∞) :
    ∫⁻ ω, f ω ∂(transitions β) = ∑' x : ℕ × ℕ, ENNReal.ofReal (strength β x) * f (rate x.1 x.2) := by
  rw [transitions, lintegral_sum_measure]
  simp only [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]

/-! ## The exact decoherence -/

/-- The squared response, as an integral over the time between. -/
theorem response_eq_cos (ω T : ℝ) : response ω T = 2 * ∫ u in (0 : ℝ)..T, (T - u) * Real.cos (u * ω) := by
  rcases eq_or_ne ω 0 with rfl | h
  · rw [response_zero]
    simp only [mul_zero, Real.cos_zero, mul_one]
    rw [intervalIntegral.integral_sub intervalIntegrable_const (by simp), intervalIntegral.integral_const, integral_id, smul_eq_mul]
    ring
  have hd : ∀ u ∈ uIcc 0 T, HasDerivAt (fun u => (T - u) * (Real.sin (u * ω) / ω) - Real.cos (u * ω) / ω ^ 2)
      ((T - u) * Real.cos (u * ω)) u := fun u _ => by
    have h1 : HasDerivAt (fun u : ℝ => u * ω) ω u := by simpa using (hasDerivAt_id u).mul_const ω
    have h2 : HasDerivAt (fun u : ℝ => T - u) (-1) u := by simpa using (hasDerivAt_id u).const_sub T
    refine ((h2.mul (h1.sin.div_const ω)).sub (h1.cos.div_const (ω ^ 2))).congr_deriv ?_
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((by fun_prop : Continuous _).intervalIntegrable _ _), response_of_ne h,
    show T * ω = 2 * (ω * T / 2) by ring, Real.cos_two_mul, Real.cos_sq']
  simp only [sub_self, zero_mul, Real.sin_zero, Real.cos_zero, zero_div, mul_zero]
  ring

/-- The weight of the constant part. -/
def still (β : ℝ) : ℝ := partition (2 * β) / partition β ^ 2

theorem hasSum_still (h : 1 < β) : HasSum (fun n => share β n * share β n) (still β) := by
  have := (hot_iff.2 (by linarith : 1 < 2 * β)).hasSum.div_const (partition β ^ 2)
  rw [← partition] at this
  refine this.congr_fun fun n => ?_
  have e : weight (2 * β) n = weight β n ^ 2 := by
    rw [weight, weight, ← Real.rpow_natCast ((n : ℝ) ^ (-β)) 2, ← Real.rpow_mul n.cast_nonneg, Nat.cast_ofNat]
    ring_nf
  rw [share, div_mul_div_comm, ← sq, ← sq, e]

theorem zeta_term (h : 1 < β) (u : ℝ) (n : ℕ) :
    1 / (n : ℂ) ^ ((β : ℂ) + u * Complex.I) = weight β n * Complex.exp (-(u * Real.log n * Complex.I)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : (β : ℂ) + u * Complex.I ≠ 0 := fun e => by
      have := congrArg Complex.re e
      simp at this
      linarith
    rw [Nat.cast_zero, Complex.zero_cpow h0, weight, Nat.cast_zero, Real.zero_rpow (by linarith)]
    simp
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [one_div, ← Complex.cpow_neg, Complex.cpow_def_of_ne_zero hn', weight_eq β hn, Complex.ofReal_exp, ← Complex.exp_add,
    ← Complex.natCast_log]
  congr 1
  push_cast
  ring

theorem zeta_eq (h : 1 < β) (u : ℝ) :
    riemannZeta (β + u * Complex.I) = ∑' n : ℕ, (weight β n * Complex.exp (-(u * Real.log n * Complex.I)) : ℂ) := by
  rw [zeta_eq_tsum_one_div_nat_cpow (by simpa using h)]
  exact tsum_congr (zeta_term h u)

theorem zeta_real (h : 1 < β) : riemannZeta β = partition β := by
  have := zeta_eq h 0
  simpa [partition, Complex.ofReal_tsum] using this

/-- The spectral form factor of the thermal state at the time `u`: how far the whole is still itself. -/
def formFactor (β u : ℝ) : ℝ := ‖riemannZeta (β + u * Complex.I)‖ ^ 2 / ‖riemannZeta β‖ ^ 2

theorem hasSum_formFactor (h : 1 < β) (u : ℝ) :
    HasSum (fun x : ℕ × ℕ => share β x.1 * share β x.2 * Real.cos (u * rate x.1 x.2)) (formFactor β u) := by
  let f : ℕ → ℂ := fun n => share β n * Complex.exp (-(u * Real.log n * Complex.I))
  have hn : ∀ n, ‖f n‖ = share β n := fun n => by
    have e : -((u : ℂ) * Real.log n * Complex.I) = ((-(u * Real.log n) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    simp only [f]
    rw [norm_mul, e, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (share_nonneg h n)]
  have hs : Summable fun n => ‖f n‖ := by simpa only [hn] using (hasSum_share h).summable
  have hs' : Summable fun n => ‖conj (f n)‖ := by simpa only [RCLike.norm_conj] using hs
  have hf : ∑' n, f n = riemannZeta (β + u * Complex.I) / riemannZeta β := by
    rw [zeta_eq h, zeta_real h, ← tsum_div_const]
    refine tsum_congr fun n => ?_
    simp only [f, share]
    push_cast
    ring
  have key := (summable_mul_of_summable_norm hs hs').hasSum
  rw [← tsum_mul_tsum_of_summable_norm hs hs', ← Complex.conj_tsum, hf, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_div, div_pow]
    at key
  have re := Complex.hasSum_re key
  rw [Complex.ofReal_re] at re
  refine re.congr_fun fun x => ?_
  have e : f x.1 * conj (f x.2) = ((share β x.1 * share β x.2 : ℝ) : ℂ) * Complex.exp (((-(u * rate x.1 x.2) : ℝ) : ℂ) * Complex.I) := by
    simp only [f, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_neg, Complex.conj_I]
    rw [mul_mul_mul_comm, ← Complex.exp_add, rate]
    push_cast
    congr 2
    ring
  rw [e, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, Real.cos_neg]

theorem hasSum_transitions (h : 1 < β) (u : ℝ) :
    HasSum (fun x : ℕ × ℕ => strength β x * Real.cos (u * rate x.1 x.2)) (formFactor β u - still β) := by
  have inj : Function.Injective fun n : ℕ => (n, n) := fun a b e => (Prod.mk.inj e).1
  have d : HasSum (fun x : ℕ × ℕ => if x.1 = x.2 then share β x.1 * share β x.2 else 0) (still β) := by
    refine (inj.hasSum_iff fun x hx => ite_eq_right fun e => hx ⟨x.1, Prod.ext rfl e⟩).1 ?_
    simpa [Function.comp_def] using hasSum_still h
  refine ((hasSum_formFactor h u).sub d).congr_fun fun x => ?_
  unfold strength
  split_ifs with e
  · simp [rate, e]
  · ring

theorem hasSum_decoherence (h : 1 < β) {T : ℝ} (hT : 0 ≤ T) :
    HasSum (fun x : ℕ × ℕ => strength β x * response (rate x.1 x.2) T) (2 * ∫ u in (0 : ℝ)..T, (T - u) * (formFactor β u - still β)) := by
  have := intervalIntegral.hasSum_integral_of_dominated_convergence (μ := volume) (a := 0) (b := T)
    (F := fun (x : ℕ × ℕ) u => (T - u) * (strength β x * Real.cos (u * rate x.1 x.2))) (f := fun u => (T - u) * (formFactor β u - still β))
    (fun x _ => T * strength β x) (fun x => (by fun_prop : Continuous _).aestronglyMeasurable)
    (fun x => .of_forall fun u hu => ?_) (.of_forall fun u _ => (summable_strength h).mul_left T) intervalIntegrable_const
    (.of_forall fun u _ => (hasSum_transitions h u).mul_left _)
  · refine (this.mul_left 2).congr_fun fun x => ?_
    rw [response_eq_cos, ← mul_assoc, mul_comm (strength β x) 2, mul_assoc, ← intervalIntegral.integral_const_mul]
    congr 2
    ext u
    ring
  · rw [uIoc_of_le hT] at hu
    rw [norm_mul, norm_mul, Real.norm_of_nonneg (by linarith [hu.2]), Real.norm_of_nonneg (strength_nonneg h x)]
    have h1 := Real.abs_cos_le_one (u * rate x.1 x.2)
    have h2 := strength_nonneg h x
    rw [Real.norm_eq_abs]
    calc (T - u) * (strength β x * |Real.cos (u * rate x.1 x.2)|) ≤ T * (strength β x * 1) := by
          gcongr
          linarith [hu.1]
      _ = _ := by ring

/-- **THEOREM** (the exact decoherence). -/
theorem decoherence_eq (h : 1 < β) {T : ℝ} (hT : 0 ≤ T) :
    decoherence (transitions β) T = ENNReal.ofReal (2 * ∫ u in (0 : ℝ)..T,
      (T - u) * (‖riemannZeta (β + u * Complex.I)‖ ^ 2 / ‖riemannZeta β‖ ^ 2 - still β)) := by
  have hs := hasSum_decoherence h hT
  simp only [formFactor] at hs
  rw [← hs.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun x => mul_nonneg (strength_nonneg h x) (response_nonneg _ _)) hs.summable, decoherence,
    lintegral_transitions]
  exact tsum_congr fun x => (ENNReal.ofReal_mul (strength_nonneg h x)).symm

/-! ## At which temperatures it goes on -/

instance : SFinite (transitions β) := by unfold transitions; infer_instance

theorem slow_transitions : slow (transitions β) = ∑' x : ℕ × ℕ, ENNReal.ofReal (strength β x) * (ENNReal.ofReal (rate x.1 x.2 ^ 2))⁻¹ :=
  lintegral_transitions _

/-- Two levels are at least so far apart. -/
theorem le_rate {n k : ℕ} (hn : 0 < n) : (k : ℝ) / (n + k) ≤ rate (n + k) n := by
  have h1 : (0 : ℝ) < n := by exact_mod_cast hn
  have h2 : (0 : ℝ) < n + k := by positivity
  have := Real.one_sub_inv_le_log_of_pos (div_pos h2 h1)
  rw [Real.log_div h2.ne' h1.ne', inv_div] at this
  rw [rate, Nat.cast_add]
  refine le_trans (le_of_eq ?_) this
  field_simp
  ring

/-- And two neighbours are no further. -/
theorem rate_le {n : ℕ} (hn : 0 < n) : rate (n + 1) n ≤ 1 / n := by
  have h1 : (0 : ℝ) < n := by exact_mod_cast hn
  have h2 : (0 : ℝ) < n + 1 := by positivity
  have := Real.log_le_sub_one_of_pos (div_pos h2 h1)
  rw [Real.log_div h2.ne' h1.ne'] at this
  rw [rate, Nat.cast_add, Nat.cast_one]
  refine this.trans (le_of_eq ?_)
  field_simp
  ring

theorem slow_warm (h : 1 < β) (h' : β ≤ 3 / 2) : slow (transitions β) = ∞ := by
  have hZ := partition_pos h
  let c : ℝ := (2 : ℝ) ^ (-(3 / 2 : ℝ)) / partition β ^ 2
  have hc : 0 < c := by positivity
  have inj : Function.Injective fun n : ℕ => (n + 1 + 1, n + 1) := fun a b e => by simpa using (Prod.mk.inj e).2
  have big : ∀ n : ℕ, ENNReal.ofReal (c * (1 / ((n : ℝ) + 1))) ≤
      ENNReal.ofReal (strength β (n + 1 + 1, n + 1)) * (ENNReal.ofReal (rate (n + 1 + 1) (n + 1) ^ 2))⁻¹ := fun n => by
    have hx : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hr0 : 0 < rate (n + 1 + 1) (n + 1) := lt_of_lt_of_le (by positivity) (le_rate (k := 1) n.succ_pos)
    have hr1 : rate (n + 1 + 1) (n + 1) ≤ 1 / ((n : ℝ) + 1) := by simpa using rate_le n.succ_pos
    rw [← ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_mul (strength_nonneg h _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hs : strength β (n + 1 + 1, n + 1) = (((n : ℝ) + 1 + 1) * ((n : ℝ) + 1)) ^ (-β) / partition β ^ 2 := by
      rw [strength, ite_eq_right (by simp), share, share, weight, weight, Real.mul_rpow (by positivity) (by positivity)]
      push_cast
      field_simp
    have hb : 2 ^ (-(3 / 2 : ℝ)) * (((n : ℝ) + 1) ^ 3)⁻¹ ≤ (((n : ℝ) + 1 + 1) * ((n : ℝ) + 1)) ^ (-β) := by
      have e : (2 : ℝ) ^ (-(3 / 2 : ℝ)) * (((n : ℝ) + 1) ^ 3)⁻¹ = (2 * ((n : ℝ) + 1) ^ 2) ^ (-(3 / 2 : ℝ)) := by
        rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast (_ + 1) 2, ← Real.rpow_mul hx.le, ← Real.rpow_natCast (_ + 1) 3,
          ← Real.rpow_neg hx.le]
        norm_num
      rw [e]
      calc (2 * ((n : ℝ) + 1) ^ 2) ^ (-(3 / 2 : ℝ)) ≤ (((n : ℝ) + 1 + 1) * ((n : ℝ) + 1)) ^ (-(3 / 2 : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith [n.cast_nonneg (α := ℝ)]) (by norm_num)
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by nlinarith [n.cast_nonneg (α := ℝ)]) (by linarith)
    have hi : ((n : ℝ) + 1) ^ 2 ≤ (rate (n + 1 + 1) (n + 1) ^ 2)⁻¹ := by
      rw [← inv_pow]
      refine pow_le_pow_left₀ hx.le ?_ 2
      rw [le_inv_comm₀ hx hr0, ← one_div]
      exact hr1
    calc c * (1 / ((n : ℝ) + 1)) = 2 ^ (-(3 / 2 : ℝ)) * (((n : ℝ) + 1) ^ 3)⁻¹ / partition β ^ 2 * ((n : ℝ) + 1) ^ 2 := by
          simp only [c]; field_simp
      _ ≤ _ := by rw [hs]; gcongr
  have dv : ∑' n : ℕ, ENNReal.ofReal (c * (1 / ((n : ℝ) + 1))) = ∞ := by
    by_contra hne
    have := ENNReal.summable_toReal hne
    have e : (fun n : ℕ => (ENNReal.ofReal (c * (1 / ((n : ℝ) + 1)))).toReal) = fun n : ℕ => c * (1 / ((n : ℝ) + 1)) :=
      funext fun n => ENNReal.toReal_ofReal (by positivity)
    rw [e] at this
    have h2 := (summable_mul_left_iff hc.ne').1 this
    exact Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).1 (by simpa using h2))
  rw [slow_transitions, eq_top_iff, ← dv]
  exact (tsum_le_tsum big).trans (tsum_comp_le_tsum_of_injective inj
    fun x : ℕ × ℕ => ENNReal.ofReal (strength β x) * (ENNReal.ofReal (rate x.1 x.2 ^ 2))⁻¹)

/-- The contribution of two levels `k` apart to the low-frequency weight. -/
theorem slow_term_le {b : ℝ} (h : 1 < β) (hb : 1 < b) (hb2 : b ≤ 2) (hbβ : b ≤ β) (n k : ℕ) :
    ENNReal.ofReal (strength β (n + k, n)) * (ENNReal.ofReal (rate (n + k) n ^ 2))⁻¹ ≤
      ENNReal.ofReal ((n : ℝ) ^ (2 - 2 * b) * (4 / partition β ^ 2 * (k : ℝ) ^ (-b))) := by
  have hZ := partition_pos h
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [strength]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [strength, share_zero h]
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h2 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have n0 : (0 : ℝ) < n := by linarith
  have k0 : (0 : ℝ) < k := by linarith
  have s0 : (0 : ℝ) < n + k := by linarith
  have hr0 : 0 < rate (n + k) n := lt_of_lt_of_le (by positivity) (le_rate hn)
  rw [← ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_mul (strength_nonneg h _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hs : strength β (n + k, n) ≤ ((n : ℝ) + k) ^ (-b) * (n : ℝ) ^ (-b) / partition β ^ 2 := by
    rw [strength, ite_eq_right (by simpa using hk.ne'), share, share, weight, weight, div_mul_div_comm, ← sq, Nat.cast_add]
    gcongr
    linarith
  have hi : (rate (n + k) n ^ 2)⁻¹ ≤ ((n : ℝ) + k) ^ (2 : ℝ) * (k : ℝ) ^ (-2 : ℝ) := by
    rw [Real.rpow_neg k0.le, Real.rpow_two, Real.rpow_two, ← div_eq_mul_inv, ← div_pow, ← inv_pow]
    refine pow_le_pow_left₀ (inv_nonneg.2 hr0.le) ?_ 2
    rw [← inv_div]
    exact inv_anti₀ (by positivity) (le_rate hn)
  have hp : ((n : ℝ) + k) ^ (2 - b) ≤ 4 * ((n : ℝ) ^ (2 - b) * (k : ℝ) ^ (2 - b)) := by
    calc ((n : ℝ) + k) ^ (2 - b) ≤ (2 * (n * k)) ^ (2 - b) := Real.rpow_le_rpow s0.le (by nlinarith) (by linarith)
      _ = 2 ^ (2 - b) * ((n : ℝ) ^ (2 - b) * (k : ℝ) ^ (2 - b)) := by
          rw [Real.mul_rpow (by norm_num) (by positivity), Real.mul_rpow n0.le k0.le]
      _ ≤ _ := by
          gcongr
          calc (2 : ℝ) ^ (2 - b) ≤ 2 ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
            _ = 4 := by norm_num
  calc strength β (n + k, n) * (rate (n + k) n ^ 2)⁻¹
      ≤ ((n : ℝ) + k) ^ (-b) * (n : ℝ) ^ (-b) / partition β ^ 2 * (((n : ℝ) + k) ^ (2 : ℝ) * (k : ℝ) ^ (-2 : ℝ)) := by gcongr
    _ = ((n : ℝ) + k) ^ (2 - b) * ((n : ℝ) ^ (-b) * (k : ℝ) ^ (-2 : ℝ) / partition β ^ 2) := by
        rw [show (2 : ℝ) - b = -b + 2 by ring, Real.rpow_add s0]; ring
    _ ≤ 4 * ((n : ℝ) ^ (2 - b) * (k : ℝ) ^ (2 - b)) * ((n : ℝ) ^ (-b) * (k : ℝ) ^ (-2 : ℝ) / partition β ^ 2) := by gcongr
    _ = (n : ℝ) ^ (2 - 2 * b) * (4 / partition β ^ 2 * (k : ℝ) ^ (-b)) := by
        rw [show (2 : ℝ) - 2 * b = (2 - b) + -b by ring, Real.rpow_add n0, show -b = (2 - b) + -2 by ring, Real.rpow_add k0 (2 - b) (-2)]
        ring

/-- Every two levels are some number apart, one way or the other. -/
def apart : Bool × ℕ × ℕ → ℕ × ℕ
  | (true, n, k) => (n + k, n)
  | (false, n, k) => (n, n + k)

theorem apart_surjective : Function.Surjective apart := fun ⟨m, n⟩ => by
  rcases le_total m n with h | h
  · exact ⟨(false, m, n - m), by rw [apart, Nat.add_sub_cancel' h]⟩
  · exact ⟨(true, n, m - n), by rw [apart, Nat.add_sub_cancel' h]⟩

theorem summable_apart {b : ℝ} (hb : 3 / 2 < b) (c : ℝ) (hc : 0 ≤ c) :
    Summable fun y : Bool × ℕ × ℕ => (y.2.1 : ℝ) ^ (2 - 2 * b) * (c * (y.2.2 : ℝ) ^ (-b)) := by
  have hA : Summable fun n : ℕ => (n : ℝ) ^ (2 - 2 * b) := Real.summable_nat_rpow.2 (by linarith)
  have hB : Summable fun k : ℕ => c * (k : ℝ) ^ (-b) := (Real.summable_nat_rpow.2 (by linarith)).mul_left _
  have hAB := hA.mul_of_nonneg hB (fun n => by positivity) (fun k => by positivity)
  have h1 : Summable fun _ : Bool => (1 : ℝ) := .of_finite
  have := h1.mul_of_nonneg hAB (fun _ => zero_le_one) (fun y => by positivity)
  simpa only [one_mul] using this

theorem slow_cold (h : 3 / 2 < β) : slow (transitions β) ≠ ∞ := by
  have h1 : 1 < β := by linarith
  obtain ⟨b, hb, hb2, hbβ⟩ : ∃ b : ℝ, 3 / 2 < b ∧ b ≤ 2 ∧ b ≤ β :=
    ⟨min β 2, lt_min h (by norm_num), min_le_right _ _, min_le_left _ _⟩
  have hG := summable_apart hb (4 / partition β ^ 2) (by positivity)
  rw [slow_transitions]
  refine ne_top_of_le_ne_top hG.tsum_ofReal_ne_top
    ((tsum_le_tsum_comp_of_surjective apart_surjective _).trans (tsum_le_tsum fun y => ?_))
  obtain ⟨c, n, k⟩ := y
  have key := slow_term_le h1 (by linarith) hb2 hbβ n k
  cases c
  · have e1 : strength β (n, n + k) = strength β (n + k, n) := by simp only [strength, eq_comm, mul_comm]
    have e2 : rate n (n + k) ^ 2 = rate (n + k) n ^ 2 := by unfold rate; ring
    simp only [apart, e1, e2]
    exact key
  · exact key

/-- **THEOREM** (at which temperatures decoherence goes on). -/
theorem unbounded_iff (h : 1 < β) : (∀ B ≠ ∞, ∃ T, B < decoherence (transitions β) T) ↔ β ≤ 3 / 2 := by
  constructor
  · intro hB
    by_contra hc
    obtain ⟨B, hB', hb⟩ := bounded_iff.2 (slow_cold (not_le.1 hc))
    obtain ⟨T, hT⟩ := hB B hB'
    exact absurd (hb T) (not_le.2 hT)
  · intro hb B hB
    by_contra hc
    push Not at hc
    exact bounded_iff.1 ⟨B, hB, hc⟩ (slow_warm h hb)

/-! ## Steady at its own temperature -/

/-- `ζ` with its pole taken out. -/
def smooth : ℂ → ℂ := Function.update (fun s => (s - 1) * riemannZeta s) 1 1

theorem smooth_one : smooth 1 = 1 := by simp [smooth]

theorem smooth_eq {s : ℂ} (h : s ≠ 1) : smooth s = (s - 1) * riemannZeta s := by simp [smooth, h]

theorem continuous_smooth : Continuous smooth := continuous_iff_continuousAt.2 fun s => by
  rcases eq_or_ne s 1 with rfl | h
  · exact continuousAt_update_same.2 riemannZeta_residue_one
  · exact (continuousAt_update_of_ne h).2 ((continuousAt_id.sub continuousAt_const).mul (differentiableAt_riemannZeta h).continuousAt)

theorem ne_one (h : 1 < β) (u : ℝ) : (β : ℂ) + u * Complex.I ≠ 1 := fun e => by
  have := congrArg Complex.re e
  simp at this
  linarith

theorem continuous_formFactor (h : 1 < β) : Continuous (formFactor β) := by
  have : Continuous fun u : ℝ => riemannZeta (β + u * Complex.I) := continuous_iff_continuousAt.2 fun u =>
    ContinuousAt.comp (f := fun u : ℝ => (β : ℂ) + u * Complex.I) (differentiableAt_riemannZeta (ne_one h u)).continuousAt (by fun_prop)
  unfold formFactor
  fun_prop

/-- Near its own temperature, the form factor has one shape. -/
theorem formFactor_eq (h : 1 < β) (v : ℝ) :
    formFactor β ((β - 1) * v) = ‖smooth (β + ((β - 1) * v : ℝ) * Complex.I)‖ ^ 2 / ‖smooth β‖ ^ 2 * (1 + v ^ 2)⁻¹ := by
  have hε : 0 < β - 1 := by linarith
  have e0 : (β : ℂ) ≠ 1 := by simpa using ne_one h 0
  have n1 : ‖(β : ℂ) + ((β - 1) * v : ℝ) * Complex.I - 1‖ ^ 2 = (β - 1) ^ 2 * (1 + v ^ 2) := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp
    ring
  have n2 : ‖(β : ℂ) - 1‖ ^ 2 = (β - 1) ^ 2 := by
    rw [show (β : ℂ) - 1 = ((β - 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [formFactor, smooth_eq (ne_one h _), smooth_eq e0, norm_mul, norm_mul, mul_pow, mul_pow, n1, n2]
  have : 0 < 1 + v ^ 2 := by positivity
  field_simp

theorem still_le (h : 1 < β) : still β ≤ partition 2 * ((β - 1) ^ 2 / ‖smooth β‖ ^ 2) := by
  have hε : 0 < β - 1 := by linarith
  have e0 : (β : ℂ) ≠ 1 := by simpa using ne_one h 0
  have hZ := partition_pos h
  have hs : ‖smooth β‖ = (β - 1) * partition β := by
    rw [smooth_eq e0, zeta_real h, show ((β : ℂ) - 1) * partition β = (((β - 1) * partition β : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have le : partition (2 * β) ≤ partition 2 := by
    refine (hot_iff.2 (by linarith)).tsum_le_tsum (fun n => ?_) (hot_iff.2 (by norm_num))
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [weight, weight, Nat.cast_zero, Real.zero_rpow (by linarith), Real.zero_rpow (by norm_num)]
    · exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by linarith)
  rw [still, hs, mul_pow, div_mul_eq_div_div, div_self (by positivity), mul_one_div]
  gcongr

theorem tendsto_smooth : Tendsto (fun β : ℝ => ‖smooth β‖) (𝓝[>] 1) (𝓝 1) := by
  have : Continuous fun β : ℝ => ‖smooth β‖ := (continuous_smooth.comp Complex.continuous_ofReal).norm
  simpa [smooth_one] using (this.tendsto 1).mono_left nhdsWithin_le_nhds

theorem tendsto_formFactor {T : ℝ} (hT : 0 < T) :
    Tendsto (fun β => (∫ u in (0 : ℝ)..T, (T - u) * formFactor β u) / (β - 1)) (𝓝[>] 1) (𝓝 (T * (Real.pi / 2))) := by
  let F : ℝ → ℝ → ℝ := fun β => (Ioc 0 (T / (β - 1))).indicator fun v =>
    (T - (β - 1) * v) * (‖smooth (β + ((β - 1) * v : ℝ) * Complex.I)‖ ^ 2 / ‖smooth β‖ ^ 2 * (1 + v ^ 2)⁻¹)
  have hot : ∀ᶠ β : ℝ in 𝓝[>] 1, 1 < β := self_mem_nhdsWithin
  have near : ∀ᶠ β : ℝ in 𝓝[>] 1, β < 2 := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num))
  have half : ∀ᶠ β : ℝ in 𝓝[>] 1, 1 / 2 < ‖smooth β‖ := tendsto_smooth.eventually_const_lt (by norm_num)
  have eps : Tendsto (fun β : ℝ => β - 1) (𝓝[>] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, hot.mono fun β h => by simpa using h⟩
    have : Continuous fun β : ℝ => β - 1 := by fun_prop
    simpa using (this.tendsto 1).mono_left nhdsWithin_le_nhds
  obtain ⟨C, hC⟩ := (isCompact_closedBall (1 : ℂ) (1 + T)).exists_bound_of_continuousOn continuous_smooth.continuousOn
  have eq : ∀ᶠ β in 𝓝[>] 1, ∫ v in Ioi (0 : ℝ), F β v = (∫ u in (0 : ℝ)..T, (T - u) * formFactor β u) / (β - 1) := by
    filter_upwards [hot] with β h
    have hε : 0 < β - 1 := by linarith
    have sub := intervalIntegral.mul_integral_comp_mul_left (a := 0) (b := T / (β - 1)) (f := fun u => (T - u) * formFactor β u) (β - 1)
    rw [mul_zero, mul_div_cancel₀ _ hε.ne'] at sub
    rw [← sub, mul_div_cancel_left₀ _ hε.ne', setIntegral_indicator measurableSet_Ioc, inter_eq_right.2 Ioc_subset_Ioi_self,
      intervalIntegral.integral_of_le (by positivity)]
    exact setIntegral_congr_fun measurableSet_Ioc fun v _ => by simp only [formFactor_eq h]
  refine Tendsto.congr' eq ?_
  have lim : ∫ v in Ioi (0 : ℝ), T * (1 + v ^ 2)⁻¹ = T * (Real.pi / 2) := by
    rw [integral_const_mul, integral_Ioi_inv_one_add_sq, Real.arctan_zero, sub_zero]
  rw [← lim]
  refine tendsto_integral_filter_of_dominated_convergence (fun v => T * (C ^ 2 * 4) * (1 + v ^ 2)⁻¹) (.of_forall fun β => ?_) ?_
    (integrable_inv_one_add_sq.const_mul _).integrableOn ?_
  · have h1 : Continuous fun v : ℝ => smooth (β + ((β - 1) * v : ℝ) * Complex.I) := continuous_smooth.comp (by fun_prop)
    have h2 : Continuous fun v : ℝ => (1 + v ^ 2)⁻¹ := (continuous_const.add (continuous_pow 2)).inv₀ fun v => (by positivity : (0 : ℝ) < 1 + v ^ 2).ne'
    exact (Continuous.aestronglyMeasurable (by fun_prop)).indicator measurableSet_Ioc
  · filter_upwards [hot, near, half] with β h h2 hh
    refine .of_forall fun v => ?_
    have hε : 0 < β - 1 := by linarith
    have hi : 0 < (1 + v ^ 2)⁻¹ := by positivity
    by_cases hv : v ∈ Ioc 0 (T / (β - 1))
    · have hv1 : (β - 1) * v ≤ T := by rw [mul_comm]; exact (le_div_iff₀ hε).1 hv.2
      have hv0 : 0 ≤ (β - 1) * v := mul_nonneg hε.le hv.1.le
      have mem : (β : ℂ) + ((β - 1) * v : ℝ) * Complex.I ∈ Metric.closedBall (1 : ℂ) (1 + T) := by
        rw [mem_closedBall_iff_norm, show (β : ℂ) + ((β - 1) * v : ℝ) * Complex.I - 1 =
          ((β - 1 : ℝ) : ℂ) + ((β - 1) * v : ℝ) * Complex.I by push_cast; ring]
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hε.le, Real.norm_of_nonneg hv0]
        linarith
      have hN := hC _ mem
      simp only [F, indicator_of_mem hv]
      rw [Real.norm_of_nonneg (mul_nonneg (by linarith) (by positivity)), ← mul_assoc]
      have q : ‖smooth (β + ((β - 1) * v : ℝ) * Complex.I)‖ ^ 2 / ‖smooth β‖ ^ 2 ≤ C ^ 2 * 4 := by
        rw [div_le_iff₀ (by positivity)]
        have a1 := pow_le_pow_left₀ (norm_nonneg _) hN 2
        have a2 : 1 / 4 ≤ ‖smooth β‖ ^ 2 := by nlinarith
        nlinarith [sq_nonneg C]
      gcongr
      linarith
    · simp only [F, indicator_of_notMem hv, norm_zero]
      positivity
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun v (hv : 0 < v) => ?_)
    have inside : ∀ᶠ β : ℝ in 𝓝[>] 1, v ∈ Ioc 0 (T / (β - 1)) := by
      filter_upwards [(eps.eventually (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (div_pos hT hv)))), hot] with β hb h
      have hε : 0 < β - 1 := by linarith
      refine ⟨hv, ?_⟩
      rw [le_div_iff₀ hε, mul_comm]
      exact ((lt_div_iff₀ hv).1 hb).le
    refine Tendsto.congr' (inside.mono fun β h => (indicator_of_mem h _).symm) ?_
    have c1 : Tendsto (fun β : ℝ => ‖smooth (β + ((β - 1) * v : ℝ) * Complex.I)‖ ^ 2) (𝓝[>] 1) (𝓝 1) := by
      have : Continuous fun β : ℝ => ‖smooth (β + ((β - 1) * v : ℝ) * Complex.I)‖ ^ 2 := (continuous_smooth.comp (by fun_prop)).norm.pow 2
      simpa [smooth_one] using (this.tendsto 1).mono_left nhdsWithin_le_nhds
    have c2 : Tendsto (fun β : ℝ => T - (β - 1) * v) (𝓝[>] 1) (𝓝 T) := by
      have : Continuous fun β : ℝ => T - (β - 1) * v := by fun_prop
      simpa using (this.tendsto 1).mono_left nhdsWithin_le_nhds
    simpa using c2.mul ((c1.div (tendsto_smooth.pow 2) (by norm_num)).mul_const (1 + v ^ 2)⁻¹)

/-- **THEOREM** (steady at its own temperature). As the whole comes to its own temperature, the decoherence is in proportion to the time. -/
theorem own_rate {T : ℝ} (hT : 0 ≤ T) :
    Tendsto (fun β => (decoherence (transitions β) T).toReal / (β - 1)) (𝓝[>] 1) (𝓝 (Real.pi * T)) := by
  have hot : ∀ᶠ β : ℝ in 𝓝[>] 1, 1 < β := self_mem_nhdsWithin
  rcases hT.eq_or_lt with rfl | hT'
  · simp [decoherence, response]
  have rest : Tendsto (fun β => still β / (β - 1)) (𝓝[>] 1) (𝓝 0) := by
    have up : Tendsto (fun β : ℝ => partition 2 * ((β - 1) / ‖smooth β‖ ^ 2)) (𝓝[>] 1) (𝓝 0) := by
      have c : Tendsto (fun β : ℝ => β - 1) (𝓝[>] 1) (𝓝 0) := by
        have : Continuous fun β : ℝ => β - 1 := by fun_prop
        simpa using (this.tendsto 1).mono_left nhdsWithin_le_nhds
      simpa using (c.div (tendsto_smooth.pow 2) (by norm_num)).const_mul (partition 2)
    refine squeeze_zero' (hot.mono fun β h => ?_) (hot.mono fun β h => ?_) up
    · exact div_nonneg (div_nonneg (partition_pos (by linarith)).le (sq_nonneg _)) (by linarith)
    · have hε : 0 < β - 1 := by linarith
      rw [div_le_iff₀ hε]
      refine (still_le h).trans (le_of_eq ?_)
      ring
  have main := ((tendsto_formFactor hT').const_mul 2).sub (rest.mul_const (T ^ 2))
  rw [zero_mul, sub_zero, show 2 * (T * (Real.pi / 2)) = Real.pi * T by ring] at main
  refine Tendsto.congr' (hot.mono fun β h => ?_) main
  have hs := hasSum_decoherence h hT
  have nn : 0 ≤ 2 * ∫ u in (0 : ℝ)..T, (T - u) * (formFactor β u - still β) :=
    hs.nonneg fun x => mul_nonneg (strength_nonneg h x) (response_nonneg _ _)
  have te := decoherence_eq h hT
  change _ = ENNReal.ofReal (2 * ∫ u in (0 : ℝ)..T, (T - u) * (formFactor β u - still β)) at te
  change _ = (decoherence (transitions β) T).toReal / (β - 1)
  rw [te, ENNReal.toReal_ofReal nn]
  have c1 : IntervalIntegrable (fun u => (T - u) * formFactor β u) volume 0 T :=
    ((by fun_prop : Continuous fun u : ℝ => T - u).mul (continuous_formFactor h)).intervalIntegrable _ _
  have c2 : IntervalIntegrable (fun u => (T - u) * still β) volume 0 T := (by fun_prop : Continuous _).intervalIntegrable _ _
  have half : ∫ u in (0 : ℝ)..T, (T - u) * still β = T ^ 2 / 2 * still β := by
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_sub intervalIntegrable_const (by simp),
      intervalIntegral.integral_const, integral_id, smul_eq_mul]
    ring
  simp only [mul_sub]
  rw [intervalIntegral.integral_sub c1 c2, half]
  ring

/-! ## One mode alone -/

theorem one_mode_rate (p a b : ℕ) : rate (p ^ a) (p ^ b) = ((a : ℝ) - b) * Real.log p := by
  rw [rate, Nat.cast_pow, Nat.cast_pow, Real.log_pow, Real.log_pow]
  ring

/-- **THEOREM** (one mode looks like quantised area). Count energy in units of the temperature `ħκ/2π`. Then an observable of the mode `p` has no
frequency below the one that area in quanta of `4 log p` Planck areas would allow (`area_quantum_gap`), and neighbouring levels of it have just that
one. -/
theorem mode_is_area_quantum {G ħ κ : ℝ} (hG : 0 < G) (hħ : 0 < ħ) (hκ : 0 < κ) {p : ℕ} (hp : p.Prime) :
    (∀ a b : ℕ, a ≠ b → κ * (4 * Real.log p * (G * ħ)) / (8 * Real.pi * G * ħ) ≤ |κ / (2 * Real.pi) * rate (p ^ a) (p ^ b)|) ∧
      ∀ a : ℕ, κ / (2 * Real.pi) * rate (p ^ (a + 1)) (p ^ a) = κ * (4 * Real.log p * (G * ħ)) / (8 * Real.pi * G * ħ) := by
  have hπ := Real.pi_pos
  have hl : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp.one_lt)
  have e : κ * (4 * Real.log p * (G * ħ)) / (8 * Real.pi * G * ħ) = κ / (2 * Real.pi) * Real.log p := by field_simp; ring
  refine ⟨fun a b hab => ?_, fun a => ?_⟩
  · have h1 : (1 : ℝ) ≤ |(a : ℝ) - b| := by
      have : (1 : ℤ) ≤ |(a : ℤ) - b| := Int.one_le_abs (sub_ne_zero.2 (by exact_mod_cast hab))
      exact_mod_cast this
    rw [e, one_mode_rate, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < κ / (2 * Real.pi)), abs_of_pos hl]
    gcongr
    nlinarith
  · rw [e, one_mode_rate]
    push_cast
    ring

end

end DimensionalUnification.HorizonZeta

#print axioms DimensionalUnification.HorizonZeta.decoherence_eq
#print axioms DimensionalUnification.HorizonZeta.unbounded_iff
#print axioms DimensionalUnification.HorizonZeta.own_rate
#print axioms DimensionalUnification.HorizonZeta.mode_is_area_quantum
