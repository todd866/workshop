import DimensionalUnification.Hangs.Dimension
import DimensionalUnification.Hangs.Hysteresis

/-!
# Where the third dimension is pinned, time stops ticking

The idea is this. The whole is usually met on three dimensions, and time ticks. With enough mass it is met on two. The third is pinned, and time
opens out into something with infinitely many dimensions that does not tick. An area is then not a sum of what might pass. It is what is left to
meet the whole on.

This file takes the simplest case, a round mass `m` with nothing around it, in units where `G = c = 1`. Schwarzschild's solution (1916) is taken as
known, and `r` is its isotropic coordinate. Two things are read from it, and a third from the whole.

* `radius`: the size of the sphere at `r`, as its area gives it. `stretch`: the length in the third direction for a step of `r`.
* `rate`: how fast a clock held at `r` ticks, against one far away.

**What is shown.**
* `opens_at_the_rate`: **the third direction opens out at exactly the rate that the clock ticks.** Go a small length outward. The sphere grows by
`rate` times that length.
* `no_mass`: with no mass both are `1` everywhere. Space opens in three dimensions, and time ticks evenly.
* `pinned`: with mass, and from the horizon outward, the sphere stops growing at one place only. It is where the clock stops, and the area there is
not zero: it is `16 π m²`.
* `ticks_on_a_line`: a held clock is read to within `ε`. Outside the horizon, the values of `t` that fit one reading take any modes of the whole
through a set of dimension one at most.
* `opens_out`: at the horizon every `t` fits, and what any `n` modes come near has dimension `n`, for every `n`. So no finite number bounds it.
* `nearly_the_whole`: this is not only so at the horizon. As the clock is held nearer to it, the mean of anything over one reading comes to its mean
over the whole.

**Why programs gather.** A program runs on excited modes, so it has energy, and by the core's equation energy is what makes clocks near it slow. One
wave of the whole is then read at two depths by clocks that do not agree.
* `rate_gradient`: outward, the rate of clocks grows by `m / R²` for each unit of length, with `4πR²` the area of the sphere there. That is Newton's
law, and it is exact. Here `m` is `G` times the mass, over `c²`.
* `phase_gradient`: so the phase of a wave gets a gradient, which grows with `t`, of its energy times that. A phase gradient is momentum, so the
wave falls. What pulls and what is pulled are both the energy, so **all programs fall alike**.
* `cost_against_falling`: **a program that does not fall has to spend locks.** To keep a wave in phase at two depths takes locks (`Hysteresis`), for
as long as it is held. With no mass it is free (`free_without_mass`). A relation between modes counts here with its drift, and not with the energy
of its modes. So the relations that last, which hardly drift, hold across depths at little cost, and a program can fall as one.
* `refraction`: **one rule from a slow fall to light.** A wave is refracted toward where its wavenumber is larger, as light is into glass. Near a
mass that has two causes: the clocks are slow, and the lengths are stretched. The clocks count once over the square of the speed, and the lengths
once, less `m / 2r`. So for a slow thing the clocks do it all, and for light the two halves are alike, far from the mass. Nothing here depends on
the energy but through the speed, so there is no rainbow.
* `deflection`: added up along a straight path at the distance `b`, that is `2m (1/v² + 1) / b`. For light it is `4m / b`: `1.75` seconds of arc at
the edge of the sun. The clocks alone give half, as Einstein had it in 1911.

That they stay together is another matter. The fall is undone as well as done, and what fell in can come out, unless a lock takes the energy up.
Which locks can is a match of energies (`CoupledOscillators.goes_over`). In the runs (`analysis/hysteresis_programs`, `form`) things of one mode
gather no more than things that cannot lock. The more modes each has, the more stay, and it is the relations of many modes that hold them.

**What is taken.** Schwarzschild's solution, and so Einstein's equation. That a phase gradient is momentum (de Broglie, 1924), and that a wave is
refracted by the gradient of `log waveNumber` across it (Huygens; geometrical optics). That the shift of clocks and the fall of a wave are one thing
is known, and so is all of `refraction` and `deflection`. That `deflection` adds up the first order of `refraction` was worked out by hand, and
checked by tracing rays, at three speeds. That the parameter `t` of the whole's evolution is what a clock far away reads: this is the join between
gravity and the whole, and it is not derived.

**What is not shown.** That mass pins the third dimension: here it is read from a known solution. That the whole is met on fewer dimensions there,
in the sense of `Dimension`: a sphere that has stopped growing still has a third direction beside it. The equality is that of a round mass in empty
space. A clock held in a rocket far from any mass also has a place where it would stop (`ClockRates.elevator_rate`), and nothing is pinned there.
And all this is for clocks that are held in place. One that falls in goes on ticking.
-/

namespace DimensionalUnification.Pinned

open MeasureTheory Set Filter Topology
open DimensionalUnification.Whole DimensionalUnification.Dimension

noncomputable section

/-! ## A round mass -/

/-- The size of the sphere at `r`: its area is `4 π radius²`. -/
def radius (m r : ℝ) : ℝ := (2 * r + m) ^ 2 / (4 * r)

/-- The length in the third direction, for a step of `r`. -/
def stretch (m r : ℝ) : ℝ := (2 * r + m) ^ 2 / (4 * r ^ 2)

/-- How fast a clock held at `r` ticks, against one far away: the redshift factor. -/
def rate (m r : ℝ) : ℝ := (2 * r - m) / (2 * r + m)

variable {m r : ℝ}

/-- These are Schwarzschild's: the rate is `√(1 - 2m/R)`, where `R` is the size of the sphere. -/
theorem rate_sq (hm : 0 ≤ m) (hr : 0 < r) : rate m r ^ 2 = 1 - 2 * m / radius m r := by
  have : 2 * r + m ≠ 0 := by positivity
  rw [rate, radius]
  field_simp
  ring

/-- **THEOREM** (the third direction opens at the rate that the clock ticks). -/
theorem opens_at_the_rate (hm : 0 ≤ m) (hr : 0 < r) : HasDerivAt (radius m) (rate m r * stretch m r) r := by
  have h0 : 2 * r + m ≠ 0 := by positivity
  have h := ((((hasDerivAt_id r).const_mul 2).add_const m).pow 2).div ((hasDerivAt_id r).const_mul 4) (by simpa using hr.ne')
  refine h.congr_deriv ?_
  simp only [Pi.pow_apply, id, rate, stretch]
  field_simp
  ring

theorem stretch_pos (hm : 0 ≤ m) (hr : 0 < r) : 0 < stretch m r := by
  have : 0 < 2 * r + m := by positivity
  rw [stretch]
  positivity

/-- **With no mass** the third direction opens fully everywhere, and every clock ticks alike. -/
theorem no_mass (hr : 0 < r) : rate 0 r = 1 ∧ HasDerivAt (radius 0) (stretch 0 r) r := by
  have h : rate 0 r = 1 := by
    rw [rate, sub_zero, add_zero, div_self (by positivity)]
  exact ⟨h, by simpa only [h, one_mul] using opens_at_the_rate le_rfl hr⟩

theorem rate_pos (hm : 0 < m) (hr : m / 2 < r) : 0 < rate m r := div_pos (by linarith) (by linarith)

theorem rate_horizon (m : ℝ) : rate m (m / 2) = 0 := by rw [rate, mul_div_cancel₀ _ two_ne_zero, sub_self, zero_div]

/-- **THEOREM** (pinned). With mass, and from the horizon outward, the sphere stops growing exactly where the clock stops. That is at one
place, and the area there is `16 π m²`. -/
theorem pinned (hm : 0 < m) (hr : m / 2 ≤ r) :
    (deriv (radius m) r = 0 ↔ rate m r = 0) ∧ (rate m r = 0 ↔ r = m / 2) ∧
      4 * Real.pi * radius m (m / 2) ^ 2 = 16 * Real.pi * m ^ 2 := by
  have h0 : 0 < r := by linarith
  refine ⟨?_, ⟨fun h => ?_, fun h => h ▸ rate_horizon m⟩, ?_⟩
  · rw [(opens_at_the_rate hm.le h0).deriv, mul_eq_zero, or_iff_left (stretch_pos hm.le h0).ne']
  · by_contra hne
    exact (rate_pos hm (lt_of_le_of_ne hr (Ne.symm hne))).ne' h
  · rw [radius]
    field_simp
    ring

/-! ## What one reading of the clock leaves open -/

/-- The values of `t` that fit one reading of the held clock, to within `ε`. The reading is the one at `t = a`. -/
def fits (m r ε a : ℝ) : Set ℝ := {t | |rate m r * (t - a)| ≤ ε}

variable {n : ℕ} {p : Fin n → Nat.Primes} {ε : ℝ}

theorem reading_eq_evolution (p : Fin n → Nat.Primes) : reading p = evolution fun X => Real.log ((p X).val : ℝ) := rfl

/-- **THEOREM** (time ticks). Outside the horizon the values of `t` that fit lie in a bounded stretch, and what the modes come near in it has
dimension one at most. -/
theorem ticks_on_a_line (hm : 0 < m) (hr : m / 2 < r) (ε a : ℝ) :
    fits m r ε a = Icc (a - ε / rate m r) (a + ε / rate m r) ∧ dimH (closure (reading p '' fits m r ε a)) ≤ 1 := by
  have hN := rate_pos hm hr
  have e : fits m r ε a = Icc (a - ε / rate m r) (a + ε / rate m r) := by
    ext t
    rw [fits, mem_ofPred_eq, abs_mul, abs_of_pos hN, mul_comm, ← le_div_iff₀ hN, abs_le, mem_Icc]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  refine ⟨e, ?_⟩
  have hc : Continuous (reading p) := continuous_pi fun X => (continuous_apply (p X)).comp continuous_flow
  rw [e, (isCompact_Icc.image hc).isClosed.closure_eq]
  exact (dimH_mono (image_subset_range _ _)).trans (reading_eq_evolution p ▸ evolution_is_a_line _)

/-- **THEOREM** (time opens out). At the horizon every `t` fits. The whole's evolution then comes near every state of the whole, and what any `n`
modes come near has dimension `n`. -/
theorem opens_out (hp : Function.Injective p) (hε : 0 ≤ ε) (m a : ℝ) :
    fits m (m / 2) ε a = univ ∧ Dense (flow '' fits m (m / 2) ε a) ∧ dimH (closure (reading p '' fits m (m / 2) ε a)) = n := by
  have e : fits m (m / 2) ε a = univ := by
    ext t
    simp [fits, rate_horizon, hε]
  refine ⟨e, ?_, ?_⟩
  · rw [e]
    exact (dense_flow_tail 0).mono (image_mono (subset_univ _))
  · rw [e, ((dense_reading hp 0).mono (image_mono (subset_univ _))).closure_eq, dimH_torus, Fintype.card_fin]

theorem rate_tendsto (hm : 0 < m) : Tendsto (rate m) (𝓝[>] (m / 2)) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, eventually_nhdsWithin_of_forall fun r hr => rate_pos hm hr⟩
  have hc : ContinuousAt (rate m) (m / 2) :=
    ContinuousAt.div (f := fun r => 2 * r - m) (g := fun r => 2 * r + m) (by fun_prop) (by fun_prop)
      (by rw [mul_div_cancel₀ _ two_ne_zero]; positivity)
  simpa only [rate_horizon] using hc.tendsto.mono_left nhdsWithin_le_nhds

/-- **THEOREM** (nearly the whole). Hold the clock nearer and nearer to the horizon. The mean of anything over the values of `t` from `a` that fit
one reading comes to its mean over the whole, however finely the clock is read. -/
theorem nearly_the_whole (hm : 0 < m) (hε : 0 < ε) (a : ℝ) (f : C(State, ℂ)) :
    Tendsto (fun r => timeAvg (fun t => f (flow (a + t))) (ε / rate m r)) (𝓝[>] (m / 2)) (𝓝 (∫ θ, f θ ∂haar)) := by
  have h := (flow_uniform_haar f).tendsto_at (flow a)
  simp only [← flow_add] at h
  refine h.comp ?_
  simp only [div_eq_mul_inv]
  exact (tendsto_inv_nhdsGT_zero.comp (rate_tendsto hm)).const_mul_atTop hε

/-! ## In phase, at two depths -/

/-- How much faster the higher clock ticks. -/
theorem rate_gap {r' : ℝ} (hm : 0 ≤ m) (hr : 0 < r) (h : r ≤ r') :
    rate m r' - rate m r = 4 * m * (r' - r) / ((2 * r + m) * (2 * r' + m)) := by
  have h1 : 2 * r + m ≠ 0 := by positivity
  have h2 : 2 * r' + m ≠ 0 := by linarith [hr.trans_le h] |> fun (h : 0 < 2 * r' + m) => h.ne'
  rw [rate, rate, div_sub_div _ _ h2 h1, div_eq_div_iff (mul_ne_zero h2 h1) (mul_ne_zero h1 h2)]; ring

/-- The phase difference of a wave with the quanta `J` between `r'` and `r`, at `t`. Both places read the one evolution, each at the rate of its
clock. -/
def phaseDifference (m r r' t : ℝ) (J : Hysteresis.Relation) : ModePhase :=
  Hysteresis.relPhase (flow (rate m r' * t)) J - Hysteresis.relPhase (flow (rate m r * t)) J

theorem phaseDifference_eq (m r r' t : ℝ) (J : Hysteresis.Relation) : phaseDifference m r r' t J =
    ((t * ((rate m r' - rate m r) * frequency J) : ℝ) : ModePhase) := by
  rw [phaseDifference, Hysteresis.relPhase_flow, Hysteresis.relPhase_flow, ← AddCircle.coe_sub]; congr 1; ring

/-- **THEOREM** (with no mass there is no phase difference). One wave read at two places stays in phase for ever. -/
theorem free_without_mass {r' : ℝ} (hr : 0 < r) (hr' : 0 < r') (t : ℝ) (J : Hysteresis.Relation) : phaseDifference 0 r r' t J = 0 := by
  rw [phaseDifference, (no_mass hr).1, (no_mass hr').1, sub_self]

/-- **THEOREM** (the gravitational acceleration). Go a small length outward. The clock's rate grows by `m / R²` times that length, where `4πR²` is
the area of the sphere there. This is Newton's law, and it is exact. -/
theorem rate_gradient (hm : 0 ≤ m) (hr : 0 < r) : HasDerivAt (rate m) (m / radius m r ^ 2 * stretch m r) r := by
  have h : 2 * r + m ≠ 0 := by positivity
  have h1 : HasDerivAt (fun r : ℝ => 2 * r - m) 2 r := by simpa using ((hasDerivAt_id r).const_mul 2).sub_const m
  have h2 : HasDerivAt (fun r : ℝ => 2 * r + m) 2 r := by simpa using ((hasDerivAt_id r).const_mul 2).add_const m
  refine (h1.div h2 h).congr_deriv ?_
  rw [radius, stretch]; field_simp; ring

/-- **THEOREM** (a phase gradient, the same for every wave of one energy). The phase of a wave changes along the length outward by its energy, times
`m / R²`, times `t`. -/
theorem phase_gradient (hm : 0 ≤ m) (hr : 0 < r) (t : ℝ) (J : Hysteresis.Relation) :
    HasDerivAt (fun x => rate m x * t * frequency J) (frequency J * (m / radius m r ^ 2) * t * stretch m r) r :=
  (((rate_gradient hm hr).mul_const t).mul_const (frequency J)).congr_deriv (by ring)

/-- **THEOREM** (the price of not falling). Keep a wave at `r` and at `r'`, further out, in phase within one window through `n` stretches, with a
lock before each that sets the phase difference `x` as it will. The length held for is bounded by `n` crossings of the window over the rate at which
the mass makes the phase difference grow. -/
theorem cost_against_falling {r' w : ℝ} (hm : 0 ≤ m) (hr : 0 < r) (h : r ≤ r') (hw : w < Real.pi / 2) (J : Hysteresis.Relation) {n : ℕ}
    {d : Fin n → ℝ} (hd : ∀ i, 0 ≤ d i)
    {x : Fin n → ModePhase} {c : ModePhase} (stay : ∀ i t, 0 ≤ t → t ≤ d i → ‖phaseDifference m r r' t J + x i - c‖ ≤ w) :
    (∑ i, d i) * (4 * m * (r' - r) / ((2 * r + m) * (2 * r' + m)) * |frequency J|) ≤ n * (2 * w) := by
  have h0 : 0 ≤ rate m r' - rate m r := by rw [rate_gap hm hr h]; have := sub_nonneg.2 h; have := hr.trans_le h; positivity
  rw [← rate_gap hm hr h, ← abs_of_nonneg h0, ← abs_mul, Finset.sum_mul]
  refine (Finset.sum_le_sum fun i _ => Hysteresis.stretch hw (c := c - x i) (hd i) fun t t0 ht => ?_).trans (by simp)
  have := stay i t t0 ht
  rwa [phaseDifference_eq, ← sub_sub_eq_add_sub] at this

/-! ## From a slow fall to light -/

/-- The wavenumber of a wave along a length of the flat `r`: its energy far away is `E` and its mass `μ`. A clock at `r` finds the energy `E /
rate`, so the momentum is `√((E / rate)² - μ²)`, and a step of `r` is `stretch` long. (Units: `ħ = 1`.) -/
def waveNumber (m E μ r : ℝ) : ℝ := stretch m r * √((E / rate m r) ^ 2 - μ ^ 2)

/-- The square of its speed, as it is found at `r`. For light it is `1`. -/
def speedSq (m E μ r : ℝ) : ℝ := 1 - (μ * rate m r / E) ^ 2

/-- **THEOREM** (one rule for all that falls). A wave is refracted by the gradient of `log waveNumber` across it. That is the change of `log rate`,
taken once over the square of the speed for the clocks, and once more, less `m / 2r`, for the lengths. For a slow thing the clocks do it all. For
light the two are alike, far from the mass. -/
theorem refraction {E μ : ℝ} (hm : 0 ≤ m) (hr : m / 2 < r) (hE : 0 < E) (hv : 0 < speedSq m E μ r) :
    HasDerivAt (fun x => Real.log (waveNumber m E μ x)) (-(4 * m / ((2 * r - m) * (2 * r + m)) * (1 / speedSq m E μ r + (1 - m / (2 * r))))) r := by
  have r0 : 0 < r := by linarith
  have a : 0 < 2 * r - m := by linarith
  have b : 0 < 2 * r + m := by linarith
  have N0 : 0 < rate m r := div_pos a b
  have n0 := N0.ne'
  have S0 : 0 < stretch m r := stretch_pos hm r0
  have Q : (E / rate m r) ^ 2 - μ ^ 2 = (E / rate m r) ^ 2 * speedSq m E μ r := by rw [speedSq]; field_simp
  have Q0 : 0 < (E / rate m r) ^ 2 - μ ^ 2 := by rw [Q]; positivity
  have dN : HasDerivAt (rate m) (4 * m / (2 * r + m) ^ 2) r :=
    (rate_gradient hm r0).congr_deriv (by rw [radius, stretch]; field_simp)
  have dS : HasDerivAt (stretch m) (-(m * (2 * r + m) / (2 * r ^ 3))) r := by
    have h := ((((hasDerivAt_id r).const_mul 2).add_const m).pow 2).div (((hasDerivAt_id r).pow 2).const_mul 4) (by simpa using r0.ne')
    refine h.congr_deriv ?_
    simp only [Pi.pow_apply, id]
    field_simp
    ring
  have dQ : HasDerivAt (fun x => (E / rate m x) ^ 2 - μ ^ 2) (-(2 * (E / rate m r) ^ 2 * (4 * m / (2 * r + m) ^ 2 / rate m r))) r := by
    have dI : HasDerivAt (fun x => E / rate m x) (-(E * (4 * m / (2 * r + m) ^ 2)) / rate m r ^ 2) r :=
      ((hasDerivAt_const r E).div dN n0).congr_deriv (by rw [zero_mul, zero_sub])
    refine ((dI.pow 2).sub_const (μ ^ 2)).congr_deriv ?_
    rw [show 2 - 1 = 1 from rfl, pow_one]
    push_cast
    field_simp
  refine ((dS.mul (dQ.sqrt Q0.ne')).log (mul_ne_zero S0.ne' (Real.sqrt_pos.2 Q0).ne')).congr_deriv ?_
  have s0 := Real.sqrt_pos.2 Q0
  have sq := Real.mul_self_sqrt Q0.le
  have step : ∀ {A B D z q : ℝ}, 0 < z → z * z = q → 0 < B → (A * z + B * (D / (2 * z))) / (B * z) = A / B + D / 2 / q := fun hz hq hB => by
    rw [← hq]; field_simp
  refine (step s0 sq S0).trans ?_
  have cut : ∀ {x y z : ℝ}, 0 < x → 0 < z → -(2 * x * y) / 2 / (x * z) = -(y / z) := fun hx hz => by field_simp
  rw [Q, cut (by positivity) hv, stretch, rate]
  have := hv.ne'
  field_simp
  ring

/-- **THEOREM** (the deflection angle). A wave goes by at the distance `b`, with the speed `v`. Add up the refraction across a straight path, to
first order in `m`: once over `v²` for the clocks, and once for the lengths. For light it is `4m / b`, and the clocks alone give half. -/
theorem deflection (m v : ℝ) {b : ℝ} (hb : 0 < b) : ∫ x : ℝ, m * (1 / v ^ 2 + 1) * (b / (b ^ 2 + x ^ 2) ^ (3 / 2 : ℝ)) = 2 * m *
    (1 / v ^ 2 + 1) / b := by
  have p : ∀ x : ℝ, 0 < b ^ 2 + x ^ 2 := fun x => by positivity
  have d : ∀ x : ℝ, HasDerivAt (fun x => x / (b * √(b ^ 2 + x ^ 2))) (b / (b ^ 2 + x ^ 2) ^ (3 / 2 : ℝ)) x := fun x => by
    have h1 : HasDerivAt (fun x : ℝ => b ^ 2 + x ^ 2) (2 * x) x := by simpa using (hasDerivAt_pow 2 x).const_add (b ^ 2)
    have s := Real.sqrt_pos.2 (p x)
    refine ((hasDerivAt_id x).div ((h1.sqrt (p x).ne').const_mul b) (by positivity)).congr_deriv ?_
    have e : (b ^ 2 + x ^ 2) ^ (3 / 2 : ℝ) = √(b ^ 2 + x ^ 2) ^ 3 := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (n := 3), ← Real.rpow_mul (p x).le]; norm_num
    rw [e]
    have q := Real.sq_sqrt (p x).le
    simp only [id]
    field_simp
    rw [q]; ring
  have top : Tendsto (fun x : ℝ => x / (b * √(b ^ 2 + x ^ 2))) atTop (𝓝 (1 / b)) := by
    have h : Tendsto (fun x : ℝ => 1 / (b * √(b ^ 2 * (x⁻¹) ^ 2 + 1))) atTop (𝓝 (1 / (b * √(b ^ 2 * 0 ^ 2 + 1)))) := by
      refine tendsto_const_nhds.div ?_ (by positivity)
      exact (((((tendsto_inv_atTop_zero).pow 2).const_mul _).add_const 1).sqrt).const_mul b
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_add, Real.sqrt_one, mul_one] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    have : √(b ^ 2 + x ^ 2) = x * √(b ^ 2 * (x⁻¹) ^ 2 + 1) := by
      rw [show b ^ 2 + x ^ 2 = x ^ 2 * (b ^ 2 * (x⁻¹) ^ 2 + 1) by field_simp, Real.sqrt_mul (sq_nonneg x), Real.sqrt_sq hx.le]
    rw [this]; field_simp
  have bot : Tendsto (fun x : ℝ => x / (b * √(b ^ 2 + x ^ 2))) atBot (𝓝 (-(1 / b))) := by
    have := (top.comp tendsto_neg_atBot_atTop).neg
    refine this.congr fun x => ?_
    simp only [Function.comp, neg_sq, neg_div, neg_neg]
  have int : Integrable fun x : ℝ => b / (b ^ 2 + x ^ 2) ^ (3 / 2 : ℝ) := by
    have pos : ∀ x : ℝ, 0 ≤ b / (b ^ 2 + x ^ 2) ^ (3 / 2 : ℝ) := fun x => by have := p x; positivity
    have h := integrableOn_Ioi_deriv_of_nonneg' (a := 0) (fun x _ => d x) (fun x _ => pos x) top
    have h' := ((integrableOn_Iic_iff_integrableOn_Iio eNorm_ne_top).2 (by simpa using h.comp_neg))
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
    have h2 : IntegrableOn (fun x : ℝ => b / (b ^ 2 + x ^ 2) ^ (3 / 2 : ℝ)) (Iic 0) := by simpa using h'
    exact h2.union h
  rw [integral_const_mul, integral_of_hasDerivAt_of_tendsto d int bot top]
  field_simp; ring

end

end DimensionalUnification.Pinned

#print axioms DimensionalUnification.Pinned.opens_at_the_rate
#print axioms DimensionalUnification.Pinned.pinned
#print axioms DimensionalUnification.Pinned.ticks_on_a_line
#print axioms DimensionalUnification.Pinned.opens_out
#print axioms DimensionalUnification.Pinned.nearly_the_whole
#print axioms DimensionalUnification.Pinned.rate_gradient
#print axioms DimensionalUnification.Pinned.phase_gradient
#print axioms DimensionalUnification.Pinned.cost_against_falling
#print axioms DimensionalUnification.Pinned.refraction
#print axioms DimensionalUnification.Pinned.deflection
