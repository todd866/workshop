import DimensionalUnification.Hangs.Cut
import DimensionalUnification.Hangs.FiniteEnergy

/-!
# A record that grows steadily outside a horizon, from modes coupled one at a time

`HorizonDecoherence`: a horizon goes on decohering a body that is held outside it, at a steady rate. With a finite total coupling that needs modes
that are coupled jointly. Here each prime mode is coupled by itself, with the weight `1/p` that the fold gives it. Those weights have no finite
total. In the time outside, that divergence is spread out evenly.

**The two clocks.** A horizon is met at the end of a finite stretch of the affine parameter, which we take to be the parameter of the whole. The time
outside is Killing time `T`. When it shows `T`, the affine distance to the horizon is `left κ T = exp (-κ T)`, with `κ` the surface gravity. So in
Killing time the horizon is never reached.

**Holding a body.** To put it in place and to let it go are two pulses, each as wide as the affine distance at which it is made. A pulse of width `s`
reaches a mode of frequency `ω` with the amplitude `exp (-ω s)`: `pulse`. `record s` is the decoherence exponent once the body has been let go at the
distance `s`.

* `record_steady`: **let go at `T`, and the record is `κ T / 2`, to within a constant, for every `T ≥ 0`.** `record_rate`: so the longer the body was
  held, the larger the record, in proportion. No mode is coupled to another, and none is slower than `log 2`.
* `bounded_off_the_fold`: **this needs the weights of the fold.** With any weights of finite total the record stays bounded, by the same clock.
* `fold_forced`: **and it forces them.** Of all the thermal weights `p^(-a)`, only `a = 1` gives a record that is finite whenever the body is let go
  and has no bound. Colder, the record stops growing. Hotter, it has no finite value once the body is near enough.
* `letting_go`: what letting go leaves in the modes has the weights `p^(-β)` with `β = 1 + 2 exp (-κ T)`. **To come nearer to the horizon is to come
  nearer to the fold**, and at no Killing time is it there.
* `energy_grows`: the energy of what letting go leaves, in the parameter of the whole, grows as `exp (κ T)`. This is the blueshift at a horizon.
  `record_le_energy`: and the record is bounded by that energy. So it is complete at no finite energy, as in `FiniteEnergy`.
* `later`: waiting outside is a change of scale. What a mode meets later is what a slower mode met before.

**How this is meant.** By the time outside, the measurement gets larger without end and is never finished. `FiniteEnergy` has what meets the fold with
a finite energy, and that leaves no record. Both can be had from one set of modes, each coupled by itself. That a horizon does both is a reading, and
is not shown.

**What is known already.** That the decoherence grows steadily in Killing time, and that this comes from the logarithm between the two times
(Danielson, Satishchandran and Wald, arXiv:2205.06279). There the modes are those of a field, with no lowest frequency, and the slow ones count. Here
the fast ones do, when the body is let go. So the law is the same and the mechanism is not. That `∑ 1/p` over the primes up to `x` grows as
`log log x` is Mertens'.

**What is taken.** That the vacuum outside is thermal, in the sense of the KMS condition, as in `Cut` and `Unruh`: then the weight of a mode is
`p^(-β)` (`weight_of_thermal`). That a mode couples with that weight, and that the record at a horizon is always finite and never finished: then `β
= 1`. `Temperature` comes to the same `β = 1` from Einstein's equation. That a body couples to the modes through its two pulses and not in between,
so that while it is still held only the first has left a record. That a pulse is made at a steady pace in Killing time, so that it is as wide as the
affine distance. Its shape: a Cauchy distribution, whose Fourier transform is `exp (-ω s)`. It has a tail that reaches past the horizon. The
strength of the coupling, set to one, so `κ / 2` is not a prediction of a rate.
**Not shown.** That the modes are those of a gravitational field.
-/

namespace DimensionalUnification.OutsideClock

open Filter Topology Set
open DimensionalUnification.SharedModes DimensionalUnification.FiniteEnergy

noncomputable section

variable {s β κ T : ℝ}

/-- The affine distance that is left to the horizon at the Killing time `T`. -/
def left (κ T : ℝ) : ℝ := Real.exp (-(κ * T))

/-- The amplitude in the mode `p` of a pulse made at the affine distance `s` from the horizon, and `s` wide. -/
def pulse (s : ℝ) (p : Nat.Primes) : ℂ := Complex.exp (((-(s * freq p) : ℝ) : ℂ) + ((-(s * freq p) : ℝ) : ℂ) * Complex.I)

/-- The decoherence exponent, with the weights `w`, when the body is put in place at the distance one and let go at the distance `s`. -/
def recordWith (w : Nat.Primes → ℝ) (s : ℝ) : ℝ := ∑' p, w p * (‖pulse s p - pulse 1 p‖ ^ 2 / 2)

/-- **The record**, with the weights of the fold. -/
def record (s : ℝ) : ℝ := recordWith (boltzmann 1) s

theorem norm_pulse (s : ℝ) (p : Nat.Primes) : ‖pulse s p‖ = boltzmann s p := by
  rw [pulse, Complex.norm_exp, boltzmann, Real.rpow_def_of_pos (by exact_mod_cast p.2.pos)]
  congr 1
  rw [Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re]
  ring

/-- **THEOREM** (waiting outside is a change of scale). -/
theorem later (κ T d : ℝ) (p : Nat.Primes) : left κ (T + d) * freq p = left κ T * (left κ d * freq p) := by
  rw [left, left, left, ← mul_assoc, ← Real.exp_add]
  congr 2
  ring

theorem boltzmann_mul (a b : ℝ) (p : Nat.Primes) : boltzmann a p * boltzmann b p = boltzmann (a + b) p := by
  rw [boltzmann, boltzmann, boltzmann, ← Real.rpow_add (by exact_mod_cast p.2.pos)]
  congr 1
  ring

/-- **THEOREM** (nearer to the horizon is nearer to the fold). -/
theorem letting_go (s : ℝ) (p : Nat.Primes) : boltzmann 1 p * ‖pulse s p‖ ^ 2 = boltzmann (1 + 2 * s) p := by
  rw [norm_pulse, sq, boltzmann_mul, boltzmann_mul]
  congr 1
  ring

theorem boltzmann_anti {a b : ℝ} (h : a ≤ b) (p : Nat.Primes) : boltzmann b p ≤ boltzmann a p :=
  Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast p.2.one_le) (by linarith)

theorem boltzmann_le_one (h : 0 ≤ s) (p : Nat.Primes) : boltzmann s p ≤ 1 :=
  (boltzmann_anti h p).trans_eq (by rw [boltzmann, neg_zero, Real.rpow_zero])

/-- The pulse that puts the body in place adds a bounded amount. -/
theorem term_near (h : 0 ≤ s) (p : Nat.Primes) :
    |boltzmann 1 p * (‖pulse s p - pulse 1 p‖ ^ 2 / 2) - boltzmann (1 + 2 * s) p / 2| ≤ 3 / 2 * boltzmann 2 p := by
  have a1 : ‖pulse s p‖ ≤ 1 := (norm_pulse s p).trans_le (boltzmann_le_one h p)
  have b1 : ‖pulse 1 p‖ ≤ 1 := (norm_pulse 1 p).trans_le (boltzmann_le_one one_pos.le p)
  have a0 := norm_nonneg (pulse s p)
  have b0 := norm_nonneg (pulse 1 p)
  have up := norm_sub_le (pulse s p) (pulse 1 p)
  have lo := abs_le.1 (abs_norm_sub_norm_le (pulse s p) (pulse 1 p))
  have d0 := norm_nonneg (pulse s p - pulse 1 p)
  have key : |‖pulse s p - pulse 1 p‖ ^ 2 - ‖pulse s p‖ ^ 2| ≤ 3 * ‖pulse 1 p‖ := by
    rw [abs_le]
    constructor
    · nlinarith [sq_abs (‖pulse s p‖ - ‖pulse 1 p‖), pow_le_pow_left₀ (abs_nonneg _) (abs_norm_sub_norm_le (pulse s p) (pulse 1 p)) 2,
        mul_nonneg b0 (sub_nonneg.2 a1), sq_nonneg ‖pulse 1 p‖]
    · nlinarith [pow_le_pow_left₀ d0 up 2, mul_nonneg b0 (sub_nonneg.2 a1), mul_nonneg b0 (sub_nonneg.2 b1)]
  rw [← letting_go, show boltzmann 1 p * (‖pulse s p - pulse 1 p‖ ^ 2 / 2) - boltzmann 1 p * ‖pulse s p‖ ^ 2 / 2 =
    boltzmann 1 p / 2 * (‖pulse s p - pulse 1 p‖ ^ 2 - ‖pulse s p‖ ^ 2) by ring, abs_mul, abs_of_pos (half_pos (boltzmann_pos 1 p))]
  refine (mul_le_mul_of_nonneg_left key (half_pos (boltzmann_pos 1 p)).le).trans_eq ?_
  rw [norm_pulse, show (2 : ℝ) = 1 + 1 by norm_num, ← boltzmann_mul]
  ring

theorem half_sq_le (a b : ℂ) : ‖a - b‖ ^ 2 / 2 ≤ ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le a b) 2, sq_nonneg (‖a‖ - ‖b‖)]

/-- **THEOREM** (it needs the weights of the fold). With weights of finite total, the record is bounded, however late the body is let go. -/
theorem bounded_off_the_fold {w : Nat.Primes → ℝ} (h0 : ∀ p, 0 ≤ w p) (hw : Summable w) (h : 0 ≤ s) : recordWith w s ≤ 2 * ∑' p, w p := by
  have b : ∀ p, w p * (‖pulse s p - pulse 1 p‖ ^ 2 / 2) ≤ 2 * w p := fun p => by
    have x := pow_le_one₀ (n := 2) (norm_nonneg _) ((norm_pulse s p).trans_le (boltzmann_le_one h p))
    have y := pow_le_one₀ (n := 2) (norm_nonneg _) ((norm_pulse 1 p).trans_le (boltzmann_le_one one_pos.le p))
    nlinarith [h0 p, half_sq_le (pulse s p) (pulse 1 p)]
  rw [recordWith, ← tsum_mul_left]
  exact (Summable.of_nonneg_of_le (fun p => mul_nonneg (h0 p) (by positivity)) b (hw.mul_left 2)).tsum_le_tsum b (hw.mul_left 2)

theorem summable_two : Summable (boltzmann 2) := summable_boltzmann (by norm_num)

theorem record_near (h : 0 < s) : |record s - (∑' p, boltzmann (1 + 2 * s) p) / 2| ≤ 3 / 2 * ∑' p, boltzmann 2 p := by
  have sb := (summable_boltzmann (show 1 < 1 + 2 * s by linarith)).div_const 2
  have sd := Summable.of_norm_bounded (summable_two.mul_left (3 / 2)) fun p => (Real.norm_eq_abs _).trans_le (term_near h.le p)
  have sr : Summable fun p => boltzmann 1 p * (‖pulse s p - pulse 1 p‖ ^ 2 / 2) := (sd.add sb).congr fun p => by ring
  rw [record, recordWith, ← tsum_div_const, ← sr.tsum_sub sb, ← tsum_mul_left]
  exact tsum_of_norm_bounded (summable_two.mul_left (3 / 2)).hasSum fun p => (Real.norm_eq_abs _).trans_le (term_near h.le p)

/-! ## The sum over the primes near the fold -/

/-- `∑ p^(-β)` is `log (1 / (β - 1))`, to within a constant. -/
theorem primes_near : ∃ D, ∀ β, 1 < β → β ≤ 3 → |∑' p, boltzmann β p + Real.log (β - 1)| ≤ D := by
  have cont : ContinuousOn (fun β : ℝ => Real.log ‖HorizonZeta.smooth β‖) (Icc 1 3) := by
    refine ContinuousOn.log ((HorizonZeta.continuous_smooth.comp Complex.continuous_ofReal).norm.continuousOn) fun β hβ => norm_ne_zero_iff.2 ?_
    rcases eq_or_lt_of_le hβ.1 with rfl | h
    · simp [HorizonZeta.smooth_one]
    · have e1 : (β : ℂ) ≠ 1 := by exact_mod_cast h.ne'
      rw [HorizonZeta.smooth_eq e1]
      exact mul_ne_zero (sub_ne_zero.2 e1) (riemannZeta_ne_zero_of_one_le_re (by simpa using h.le))
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn cont
  refine ⟨B + ∑' p, boltzmann 2 p, fun β h h3 => ?_⟩
  have e1 : (β : ℂ) ≠ 1 := by exact_mod_cast h.ne'
  have a := log_zeta_near (s := β) (by simpa using h)
  have ta : ∀ p : Nat.Primes, (((p : ℕ) : ℂ) ^ (-(β : ℂ))).re = boltzmann β p := fun p => by
    rw [boltzmann, ← Complex.ofReal_natCast, ← Complex.ofReal_neg, ← Complex.ofReal_cpow (by positivity), Complex.ofReal_re]
  simp only [ta] at a
  have b := hB β ⟨h.le, h3⟩
  have z : ‖riemannZeta β‖ ≠ 0 := norm_ne_zero_iff.2 (riemannZeta_ne_zero_of_one_le_re (by simpa using h.le))
  have n : ‖(β : ℂ) - 1‖ = β - 1 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  rw [HorizonZeta.smooth_eq e1, norm_mul, n, Real.log_mul (by linarith) z, Real.norm_eq_abs] at b
  rw [abs_le] at a b ⊢
  constructor <;> linarith [a.1, a.2, b.1, b.2]

/-! ## In Killing time -/

theorem left_pos (κ T : ℝ) : 0 < left κ T := Real.exp_pos _

theorem left_le_one (hκ : 0 ≤ κ) (hT : 0 ≤ T) : left κ T ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hκ hT))

/-- **THEOREM** (the record grows in proportion to the Killing time at which the body is let go). -/
theorem record_steady : ∃ D, ∀ κ T, 0 ≤ κ → 0 ≤ T → |record (left κ T) - κ * T / 2| ≤ D := by
  obtain ⟨D, hD⟩ := primes_near
  refine ⟨3 / 2 * ∑' p, boltzmann 2 p + (D + Real.log 2) / 2, fun κ T hκ hT => ?_⟩
  have p := left_pos κ T
  have a := abs_le.1 (record_near p)
  have b := abs_le.1 (hD (1 + 2 * left κ T) (by linarith) (by linarith [left_le_one hκ hT]))
  rw [add_sub_cancel_left, Real.log_mul two_ne_zero p.ne', left, Real.log_exp, ← left] at b
  have := log_two_pos
  rw [abs_le]
  constructor <;> linarith [a.1, a.2, b.1, b.2]

/-- **THEOREM** (in proportion: half the surface gravity, at the coupling one). -/
theorem record_rate (hκ : 0 ≤ κ) : Tendsto (fun T => record (left κ T) / T) atTop (𝓝 (κ / 2)) := by
  obtain ⟨D, hD⟩ := record_steady
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ ((tendsto_const_nhds (x := D)).div_atTop tendsto_id)
  filter_upwards [eventually_gt_atTop 0] with T hT
  rw [show record (left κ T) / T - κ / 2 = (record (left κ T) - κ * T / 2) / T by field_simp, norm_div, Real.norm_eq_abs, Real.norm_of_nonneg hT.le]
  exact div_le_div_of_nonneg_right (hD κ T hκ hT.le) hT.le

theorem strength_upper {h : ℝ} (hh : 0 < h) (hβ : 1 < β - h) : h * strength β ≤ ∑' p, boltzmann (β - h) p - ∑' p, boltzmann β p := by
  have s1 := summable_boltzmann hβ
  have s2 := summable_boltzmann (show 1 < β by linarith)
  rw [strength, ← tsum_mul_left, ← s1.tsum_sub s2]
  refine ((summable_strength (show 1 < β by linarith)).mul_left h).tsum_le_tsum (fun p => ?_) (s1.sub s2)
  have e : boltzmann (β - h) p = boltzmann β p * Real.exp (h * freq p) := by
    rw [show β - h = β + -h by ring, ← boltzmann_mul, boltzmann, boltzmann, Real.rpow_def_of_pos (by exact_mod_cast p.2.pos : (0 : ℝ) < p) (- -h)]
    congr 2; ring
  rw [e]
  nlinarith [Real.add_one_le_exp (h * freq p), boltzmann_pos β p]

theorem strength_lower {h : ℝ} (hh : 0 < h) (hβ : 1 < β) : ∑' p, boltzmann β p - ∑' p, boltzmann (β + h) p ≤ h * strength β := by
  have s1 := summable_boltzmann hβ
  have s2 := summable_boltzmann (show 1 < β + h by linarith)
  rw [strength, ← tsum_mul_left, ← s1.tsum_sub s2]
  refine (s1.sub s2).tsum_le_tsum (fun p => ?_) ((summable_strength hβ).mul_left h)
  have e : boltzmann (β + h) p = boltzmann β p * Real.exp (-(h * freq p)) := by
    rw [← boltzmann_mul, boltzmann, boltzmann, Real.rpow_def_of_pos (by exact_mod_cast p.2.pos : (0 : ℝ) < p) (-h)]
    congr 2; ring
  rw [e]
  nlinarith [Real.add_one_le_exp (-(h * freq p)), boltzmann_pos β p]

/-- **THEOREM** (the record is bounded by its energy), to within what the first pulse leaves. -/
theorem record_le_energy (h : 0 < s) : record s ≤ strength (1 + 2 * s) / Real.log 2 + ∑' p, boltzmann 3 p := by
  have h1 : 1 < 1 + 2 * s := by linarith
  have s1 := summable_boltzmann h1
  have s3 : Summable (boltzmann 3) := summable_boltzmann (by norm_num)
  have b : ∀ p, boltzmann 1 p * (‖pulse s p - pulse 1 p‖ ^ 2 / 2) ≤ boltzmann (1 + 2 * s) p + boltzmann 3 p := fun p => by
    rw [← letting_go, show (3 : ℝ) = 1 + 2 * 1 by norm_num, ← letting_go, ← mul_add]
    exact mul_le_mul_of_nonneg_left (half_sq_le _ _) (boltzmann_pos 1 p).le
  refine ((Summable.of_nonneg_of_le (fun p => mul_nonneg (boltzmann_pos 1 p).le (by positivity)) b (s1.add s3)).tsum_le_tsum b (s1.add s3)).trans ?_
  rw [s1.tsum_add s3]
  gcongr
  exact total_le_energy (fun p => (boltzmann_pos _ p).le) (summable_strength h1).hasSum

theorem summable_record (h : 0 < s) : Summable fun p => boltzmann 1 p * (‖pulse s p - pulse 1 p‖ ^ 2 / 2) :=
  .of_nonneg_of_le (fun p => mul_nonneg (boltzmann_pos 1 p).le (by positivity)) (fun p => by
    have := mul_le_mul_of_nonneg_left (half_sq_le (pulse s p) (pulse 1 p)) (boltzmann_pos 1 p).le
    rwa [mul_add, letting_go, letting_go] at this)
    ((summable_boltzmann (show 1 < 1 + 2 * s by linarith)).add (summable_boltzmann (show (1 : ℝ) < 1 + 2 * 1 by norm_num)))

/-- Hotter than the fold, the record has no finite value once the body is let go near enough. -/
theorem not_summable_hot {a : ℝ} (ha : a < 1) : ∃ s > 0, ¬Summable fun p => boltzmann a p * (‖pulse s p - pulse 1 p‖ ^ 2 / 2) := by
  refine ⟨min (1 / 2) ((1 - a) / 2), lt_min (by norm_num) (by linarith), fun hs => ?_⟩
  set s := min (1 / 2) ((1 - a) / 2)
  have s1 : s ≤ 1 / 2 := min_le_left _ _
  have s2 : s ≤ (1 - a) / 2 := min_le_right _ _
  have : Summable (boltzmann (a + 2 * s)) := by
    refine .of_nonneg_of_le (fun p => (boltzmann_pos _ p).le) (fun p => ?_) (hs.mul_left 32)
    have half : boltzmann (1 / 2) p ≤ 3 / 4 := by
      have q : boltzmann (1 / 2) p * boltzmann (1 / 2) p ≤ 1 / 2 := by
        rw [boltzmann_mul, show (1 / 2 + 1 / 2 : ℝ) = 1 by norm_num]; exact boltzmann_le_half le_rfl p
      nlinarith [boltzmann_pos (1 / 2) p]
    have e : boltzmann 1 p ≤ boltzmann s p * (3 / 4) := by
      rw [show (1 : ℝ) = s + (1 - s) by ring, ← boltzmann_mul]
      exact mul_le_mul_of_nonneg_left ((boltzmann_anti (by linarith) p).trans half) (boltzmann_pos s p).le
    have d := norm_sub_norm_le (pulse s p) (pulse 1 p)
    rw [norm_pulse, norm_pulse] at d
    have g : boltzmann s p ^ 2 ≤ 16 * ‖pulse s p - pulse 1 p‖ ^ 2 := by nlinarith [boltzmann_pos s p]
    have e2 : boltzmann (a + 2 * s) p = boltzmann a p * boltzmann s p ^ 2 := by rw [sq, boltzmann_mul, boltzmann_mul]; congr 1; ring
    rw [e2]
    nlinarith [mul_le_mul_of_nonneg_left g (boltzmann_pos a p).le]
  have := Nat.Primes.summable_rpow.1 this
  linarith

/-- **THEOREM** (the KMS condition gives the thermal weights). Let a view have thermal correlations at the inverse temperature `β`. Then one quantum
more in the mode of `p` has the weight `p^(-β)`. This is the condition that `Cut` puts on the vacuum. -/
theorem weight_of_thermal {B : Type*} [Fintype B] [DecidableEq B] {E : B → ℝ} {ρ : Matrix B B ℂ} (h : Cut.IsThermalView E β ρ) (h1 : ρ.trace = 1)
    {i j : B} {p : Nat.Primes} (gap : E i = E j + freq p) : ρ i i = (boltzmann β p : ℂ) * ρ j j := by
  have : Nonempty B := ⟨i⟩
  have p0 : (0 : ℝ) < p := by exact_mod_cast p.2.pos
  have e : Real.exp (-β * E i) = boltzmann β p * Real.exp (-β * E j) := by
    rw [gap, boltzmann, Real.rpow_def_of_pos p0, ← Real.exp_add]
    congr 1
    simp only [freq]
    ring
  rw [Cut.gibbs_of_thermal h h1, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq, ← Complex.ofReal_mul]
  congr 1
  simp only [S1.gibbsDist]
  rw [e, mul_div_assoc]

/-- **THEOREM** (the weights of the fold are forced). Among the thermal weights `p^(-a)`, only `a = 1` gives a record that is finite whenever the
body is let go, and has no bound. -/
theorem fold_forced (a : ℝ) : ((∀ s > 0, Summable fun p => boltzmann a p * (‖pulse s p - pulse 1 p‖ ^ 2 / 2)) ∧
    ∀ B, ∃ s > 0, B < recordWith (boltzmann a) s) ↔ a = 1 := by
  constructor
  · rintro ⟨fin, unb⟩
    rcases lt_trichotomy a 1 with h | h | h
    · obtain ⟨s, hs, n⟩ := not_summable_hot h
      exact absurd (fin s hs) n
    · exact h
    · obtain ⟨s, hs, n⟩ := unb (2 * ∑' p, boltzmann a p)
      exact absurd n (not_lt.2 (bounded_off_the_fold (fun p => (boltzmann_pos a p).le) (summable_boltzmann h) hs.le))
  · rintro rfl
    refine ⟨fun s hs => summable_record hs, fun B => ?_⟩
    obtain ⟨D, hD⟩ := record_steady
    refine ⟨left 1 (2 * (|B| + |D| + 1)), left_pos _ _, ?_⟩
    have := abs_le.1 (hD 1 (2 * (|B| + |D| + 1)) zero_le_one (by positivity))
    show B < record _
    linarith [this.1, le_abs_self B, le_abs_self D]

/-- **THEOREM** (the blueshift). The energy of what letting go leaves, in the parameter of the whole, grows as `exp (κ T)`. -/
theorem energy_grows : ∃ a b, 0 < a ∧ ∀ κ T, 0 ≤ κ → 0 ≤ T → a * Real.exp (κ * T) ≤ strength (1 + 2 * left κ T) ∧
    strength (1 + 2 * left κ T) ≤ b * Real.exp (κ * T) := by
  obtain ⟨D, hD⟩ := primes_near
  let A := Real.exp (2 * D + 1)
  have A0 : 0 < A := Real.exp_pos _
  let m := boltzmann 3 two * freq two
  have m0 : 0 < m := mul_pos (boltzmann_pos _ _) (freq_pos _)
  refine ⟨min (1 / (2 * A)) (m / (1 + A)), Real.log 2 + 2 * D, lt_min (by positivity) (by positivity), fun κ T hκ hT => ?_⟩
  have p := left_pos κ T
  have p1 := left_le_one hκ hT
  have inv : Real.exp (κ * T) = 1 / left κ T := by rw [left, Real.exp_neg, one_div, inv_inv]
  rw [inv]
  generalize left κ T = s at p p1
  have b := abs_le.1 (hD (1 + 2 * s) (by linarith) (by linarith))
  rw [add_sub_cancel_left, Real.log_mul two_ne_zero p.ne'] at b
  constructor
  · by_cases c : (1 + A) * s ≤ 1
    · have l := strength_lower (β := 1 + 2 * s) (h := A * (2 * s)) (by positivity) (by linarith)
      have d := abs_le.1 (hD (1 + 2 * s + A * (2 * s)) (by nlinarith) (by nlinarith))
      have g : Real.log (1 + 2 * s + A * (2 * s) - 1) = Real.log (1 + A) + (Real.log 2 + Real.log s) := by
        rw [← Real.log_mul two_ne_zero p.ne', ← Real.log_mul (by positivity) (by positivity)]; congr 1; ring
      rw [g] at d
      have k : 2 * D + 1 ≤ Real.log (1 + A) := by rw [Real.le_log_iff_exp_le (by positivity)]; linarith
      have q : 1 ≤ A * (2 * s) * strength (1 + 2 * s) := by linarith [b.1, d.2]
      calc min (1 / (2 * A)) (m / (1 + A)) * (1 / s) ≤ 1 / (2 * A) * (1 / s) := by gcongr; exact min_le_left _ _
        _ = 1 / (A * (2 * s)) := by field_simp
        _ ≤ strength (1 + 2 * s) := by rw [div_le_iff₀ (by positivity)]; linarith
    · have c : 1 / s ≤ 1 + A := by rw [div_le_iff₀ p]; linarith
      calc min (1 / (2 * A)) (m / (1 + A)) * (1 / s) ≤ m / (1 + A) * (1 + A) := by gcongr; exact min_le_right _ _
        _ = m := by field_simp
        _ ≤ boltzmann (1 + 2 * s) two * freq two := mul_le_mul_of_nonneg_right (boltzmann_anti (by linarith) _) (freq_pos _).le
        _ ≤ strength (1 + 2 * s) := (summable_strength (by linarith)).le_tsum two fun q _ => (mul_pos (boltzmann_pos _ q) (freq_pos q)).le
  · have u := strength_upper (β := 1 + 2 * s) (h := s) p (by linarith)
    have d := abs_le.1 (hD (1 + 2 * s - s) (by linarith) (by linarith))
    rw [show 1 + 2 * s - s - 1 = s by ring] at d
    rw [mul_one_div, le_div_iff₀ p]
    linarith [b.1, d.2]

end

end DimensionalUnification.OutsideClock

#print axioms DimensionalUnification.OutsideClock.later
#print axioms DimensionalUnification.OutsideClock.letting_go
#print axioms DimensionalUnification.OutsideClock.record_steady
#print axioms DimensionalUnification.OutsideClock.record_rate
#print axioms DimensionalUnification.OutsideClock.energy_grows
#print axioms DimensionalUnification.OutsideClock.bounded_off_the_fold
#print axioms DimensionalUnification.OutsideClock.record_le_energy
#print axioms DimensionalUnification.OutsideClock.weight_of_thermal
#print axioms DimensionalUnification.OutsideClock.fold_forced
