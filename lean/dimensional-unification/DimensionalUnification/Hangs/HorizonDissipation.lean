import DimensionalUnification.Hangs.HorizonDecoherence
import DimensionalUnification.Hangs.HorizonCoupling

/-!
# The dissipation of a horizon

`HorizonDecoherence` finds that a warm horizon goes on decohering a body, at a rate set by its friction `γ`, and `γ` was put in. Here it is matched
to the energy of a perturbation, with no constant beyond the area limit `η`, which the core leaves free.

A perturbation is switched on and off, `amount τ` in the horizon's own time `τ`. It strains the horizon by `amount τ` times `h`, the strain at full
strength. `‖h‖` is the size of its trace-free part. On the horizon's light rays the affine parameter is `v = exp (κ τ)`, and `shear` is half the
rate of the strain there.
* `own_energy`: let the shear count as an energy flux, `‖shear‖² / 8πG`. Then the energy that crosses is `‖h‖² / 32πG` times `∫ amount'²`, whatever
  `κ` is. So it is viscous: it goes by the square of the rate.
* `area_grows`: the area grows by just that energy over the temperature, when light is focused by the shear and no other entropy is produced.
* `absorbed_eq`: the oscillators of a horizon with friction `γ` absorb the energy `πħγ ∫ amount'²`.
* `size_iff`: **if those two are to be the same energy, `γ` has to be `η/8π²` times `‖h‖²`, integrated over the horizon.** `exists_push`: there are
  such perturbations.
* `decoherence_rate_ge`: put that into `HorizonDecoherence.thermal_decoherence`. Then a body in a superposition of two places, whose fields differ
  by the strain `h`, decoheres at least at the rate `κη/2π⁴` times `‖h‖²`, integrated over the horizon.

**The number.** For a hole of mass `M` without spin, and a tidal field `E` that changes slowly, this gives the friction `(16/45) G⁵M⁶/c¹³` times the
square of the change of `E`. That is Poisson's formula (gr-qc/0407050). It was checked by hand and in numbers, and is not proved here.

**What is known already.** All of the physics. A horizon has the dissipation of a fluid with shear viscosity `1/16πG` (Hawking and Hartle 1972,
Damour 1978), and the steady rate is friction times temperature (arXiv:2405.00804, arXiv:2405.02227). `size_iff` is that result with `G = 1/4ħη`.
This is Einstein's number, not a prediction of the programme.

**What is taken.** That the shear counts as an energy flux. The core's own statement of focusing has no shear. That the strain follows the
perturbation at once, so it is slow. That what the horizon's oscillators absorb is the energy that crosses. The form of
`HorizonDecoherence.friction`, and that `absorbed` is what it absorbs: `γν` is its spectral density without the thermal factor, and `absorbed`
integrates over every frequency, where `friction` stops at some frequency `m₀`. And `h`, which comes from Einstein's equation around the hole.

**What is not shown.** That the coupling of the whole in `HorizonFriction` has this size. There `γ` would lie between `g` and `G`.
-/

namespace DimensionalUnification.HorizonDissipation

open MeasureTheory Filter Topology Set
open DimensionalUnification.HorizonDecoherence DimensionalUnification.HorizonCoupling
open scoped ContDiff FourierTransform ENNReal ComplexConjugate

noncomputable section

/-- A perturbation that is switched on and off again, smoothly. -/
structure Push where
  amount : ℝ → ℝ
  smooth : ContDiff ℝ ∞ amount
  ends : HasCompactSupport amount

namespace Push

variable (p : Push)

/-- Its rate of change. -/
def rate : ℝ → ℝ := deriv p.amount

/-- The square of the rate, integrated over the time. -/
def effort : ℝ := ∫ t, p.rate t ^ 2

theorem hasDeriv (t : ℝ) : HasDerivAt p.amount (p.rate t) t := (p.smooth.differentiable (by simp)).differentiableAt.hasDerivAt

theorem rate_smooth : ContDiff ℝ ∞ p.rate := (contDiff_infty_iff_deriv.1 p.smooth).2

theorem rate_ends : HasCompactSupport p.rate := p.ends.deriv

/-- A time before which and after which nothing changes. -/
def far : ℝ := p.rate_ends.exists_pos_le_norm.choose

theorem rate_far {t : ℝ} (h : p.far ≤ |t|) : p.rate t = 0 := p.rate_ends.exists_pos_le_norm.choose_spec.2 t h

/-- If the perturbation is not zero, this is positive. -/
theorem effort_pos {t : ℝ} (h : p.rate t ≠ 0) : 0 < p.effort :=
  Continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero (f := fun t => p.rate t ^ 2) (p.rate_smooth.continuous.pow 2)
    (p.rate_ends.comp_left (g := fun x : ℝ => x ^ 2) (by simp)) (fun _ => sq_nonneg _) (pow_ne_zero 2 h)

/-- There are perturbations for which it is positive. -/
theorem exists_push : ∃ p : Push, p.effort ≠ 0 := by
  let f : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  let p : Push := ⟨f, f.contDiff, f.hasCompactSupport⟩
  by_contra! k
  have z : ∀ t, deriv p.amount t = 0 := fun t => by
    by_contra h
    exact (p.effort_pos h).ne' (k p)
  have c := is_const_of_deriv_eq_zero (p.smooth.differentiable (by simp)) z 0 3
  have h0 : p.amount 0 = 1 := f.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one)
  have h3 : p.amount 3 = 0 := f.zero_of_le_dist (by simp [f]; norm_num)
  rw [h0, h3] at c
  exact one_ne_zero c

/-! ## The energy that crosses -/

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {κ G : ℝ}

/-- The shear of the horizon's light rays at the affine parameter `v`: half the rate of the strain. -/
def shear (κ : ℝ) (h : V) (v : ℝ) : V := (p.rate (Real.log v / κ) / (2 * κ * v)) • h

/-- It is half the rate of the strain. -/
theorem shear_is_half_rate (h : V) {v : ℝ} (hv : 0 < v) :
    HasDerivAt (fun v => (1 / 2 : ℝ) • p.amount (Real.log v / κ) • h) (p.shear κ h v) v := by
  have := (((p.hasDeriv (Real.log v / κ)).comp v ((Real.hasDerivAt_log hv.ne').div_const κ)).smul_const h).const_smul (1 / 2 : ℝ)
  refine this.congr_deriv ?_
  rw [shear, smul_smul]
  congr 1
  rw [div_eq_mul_inv (p.rate _), mul_inv, mul_inv]
  ring

theorem norm_shear (h : V) (v : ℝ) : ‖p.shear κ h v‖ ^ 2 = p.rate (Real.log v / κ) ^ 2 * ‖h‖ ^ 2 / (4 * κ ^ 2 * v ^ 2) := by
  rw [shear, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, div_pow]
  ring

/-- The shear as an energy flux. -/
def ripple (hκ : 0 < κ) (hG : 0 < G) (h : V) : Falls where
  f v := if 0 < v then ‖p.shear κ h v‖ ^ 2 / (8 * Real.pi * G) else 0
  b := Real.exp (κ * p.far)
  nonneg v := by have := Real.pi_pos; split_ifs <;> positivity
  after v hv := by
    have h0 : 0 < v := (Real.exp_pos _).trans_le hv
    have h1 : p.far ≤ Real.log v / κ := by rw [le_div_iff₀ hκ, mul_comm]; exact (Real.le_log_iff_exp_le h0).2 hv
    rw [ite_eq_left h0, norm_shear, p.rate_far (h1.trans (le_abs_self _))]; simp
  cont := by
    refine continuous_iff_continuousAt.2 fun v => ?_
    rcases lt_or_ge v (Real.exp (-(κ * p.far))) with hv | hv
    · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [Iio_mem_nhds hv] with u hu
      split_ifs with h0
      · have h1 : Real.log u / κ ≤ -p.far := by
          rw [div_le_iff₀ hκ]; have := (Real.log_lt_iff_lt_exp h0).2 hu; linarith
        rw [norm_shear, p.rate_far (by rw [le_abs]; right; linarith)]; simp
      · rfl
    · have h0 : 0 < v := (Real.exp_pos _).trans_le hv
      have c : ContinuousAt (fun v => p.rate (Real.log v / κ) ^ 2 * ‖h‖ ^ 2 / (4 * κ ^ 2 * v ^ 2) / (8 * Real.pi * G)) v := by
        have := p.rate_smooth.continuous
        have l : ContinuousAt (fun v => p.rate (Real.log v / κ)) v :=
          this.continuousAt.comp ((Real.continuousAt_log h0.ne').div_const κ)
        exact (((l.pow 2).mul_const _).div (by fun_prop) (by positivity)).div_const _
      refine c.congr ?_
      filter_upwards [Ioi_mem_nhds h0] with u hu
      rw [ite_eq_left (show 0 < u from hu), norm_shear]

/-- **THEOREM** (it is viscous). The energy that crosses, on the horizon's own clock, is `‖h‖² / 32πG` times the integrated square of the rate. -/
theorem own_energy (hκ : 0 < κ) (hG : 0 < G) (h : V) : κ * (p.ripple hκ hG h).heat 0 = ‖h‖ ^ 2 / (32 * Real.pi * G) * p.effort := by
  have hπ := Real.pi_pos
  set F := p.ripple hκ hG h with hF
  have e1 : F.heat 0 = ∫ u in Ioi 0, u * F.f u := by
    rw [Falls.heat, intervalIntegral.integral_of_le (show (0 : ℝ) ≤ F.b from (Real.exp_pos _).le)]
    simp only [sub_zero]
    refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self fun u hu => ?_).symm
    have : F.b ≤ u := by by_contra k; exact hu.2 ⟨hu.1, (not_le.1 k).le⟩
    rw [F.after u this, mul_zero]
  have e2 : ∫ u in Ioi 0, u * F.f u = ∫ u in Ioi 0, u⁻¹ • ((fun x => ‖h‖ ^ 2 / (32 * Real.pi * G * κ ^ 2) * p.rate (x / κ) ^ 2) (Real.log u)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
    have h0 : 0 < u := hu
    simp only [hF, ripple, ite_eq_left h0, norm_shear, smul_eq_mul]
    field_simp
    ring
  rw [e1, e2, integral_comp_log_Ioi_zero fun x => ‖h‖ ^ 2 / (32 * Real.pi * G * κ ^ 2) * p.rate (x / κ) ^ 2, integral_const_mul, Measure.integral_comp_div (fun x => p.rate x ^ 2), abs_of_pos hκ, smul_eq_mul, effort]
  field_simp

/-- **THEOREM** (the area grows by the energy over the temperature). Let the area `A` of a patch, in units of itself, be focused by the shear, and be
steady at the end, with `s` for `η` and `G = 1/4ħs`. Then what it gains, times `s`, is the energy that crosses over `ħκ/2π`. -/
theorem area_grows {ħ s : ℝ} (hħ : 0 < ħ) (hs : 0 < s) (hκ : 0 < κ) (hG : 0 < G) (e : G = 1 / (4 * ħ * s)) (h : V) {A A' : ℝ → ℝ}
    (hA : ∀ v, HasDerivAt A (A' v) v) (focused : ∀ v, HasDerivAt A' (-(if 0 < v then ‖p.shear κ h v‖ ^ 2 else 0)) v)
    (decoherence_linear : A' (p.ripple hκ hG h).b = 0) :
    s * (A (p.ripple hκ hG h).b - A 0) = κ * (p.ripple hκ hG h).heat 0 / (ħ * κ / (2 * Real.pi)) := by
  have hπ := Real.pi_pos
  rw [((p.ripple hκ hG h).focusing_iff hħ hs e hA).2 ⟨fun v => (focused v).congr_deriv ?_, decoherence_linear⟩ 0]
  · field_simp
  · simp only [ripple]
    split_ifs
    · field_simp
    · simp

/-! ## The energy that is absorbed -/

/-- The amplitude left in an oscillator of the frequency `ν` when the perturbation is over. -/
def moved (ν : ℝ) : ℂ := ∫ t, Complex.exp (-(ν * t : ℝ) * Complex.I) * p.amount t

/-- The energy that the oscillators of a horizon with friction `γ` absorb from the perturbation. At the frequency `ν` the spectral density is `γ ν`,
and each quantum is `ħν`. -/
def absorbed (ħ γ : ℝ) : ℝ := ∫ ν in Ioi 0, ħ * ν * (γ * ν) * ‖p.moved ν‖ ^ 2

theorem moved_neg (ν : ℝ) : p.moved (-ν) = conj (p.moved ν) := by
  rw [moved, moved, ← integral_conj]
  refine integral_congr_ae (.of_forall fun t => ?_)
  simp only [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_neg, Complex.conj_I]
  congr 2
  push_cast
  ring

/-- **THEOREM** (what is absorbed). It is `πħγ` times the integrated square of the rate. -/
theorem absorbed_eq (ħ γ : ℝ) : p.absorbed ħ γ = Real.pi * ħ * γ * p.effort := by
  have hπ := Real.pi_pos
  set a : ℝ → ℂ := fun t => p.amount t with ha
  have a1 : ContDiff ℝ ∞ a := Complex.ofRealCLM.contDiff.comp p.smooth
  have a2 : HasCompactSupport a := p.ends.comp_left (g := fun x : ℝ => (x : ℂ)) Complex.ofReal_zero
  have d : deriv a = fun t => (p.rate t : ℂ) := funext fun t => (p.hasDeriv t).ofReal_comp.deriv
  have d1 : ContDiff ℝ ∞ (deriv a) := (contDiff_infty_iff_deriv.1 a1).2
  have key := SchwartzMap.integral_norm_sq_fourier (a2.deriv.toSchwartzMap d1)
  rw [SchwartzMap.fourier_coe] at key
  have c : ((a2.deriv.toSchwartzMap d1 : SchwartzMap ℝ ℂ) : ℝ → ℂ) = deriv a := rfl
  rw [c, Real.fourier_deriv (a1.continuous.integrable_of_hasCompactSupport a2) (a1.differentiable (by simp))
    (d1.continuous.integrable_of_hasCompactSupport a2.deriv)] at key
  set w : ℝ → ℝ := fun ν => ν ^ 2 * ‖p.moved ν‖ ^ 2 with hw
  have f : ∀ x, 𝓕 a x = p.moved (2 * Real.pi * x) := fun x => by
    rw [Real.fourier_real_eq_integral_exp_smul, moved]
    refine integral_congr_ae (.of_forall fun t => ?_)
    simp only [smul_eq_mul, ha]
    congr 3
    push_cast
    ring
  have l : ∫ x : ℝ, ‖(2 * Real.pi * Complex.I * x : ℂ) • 𝓕 a x‖ ^ 2 = ∫ x, w (2 * Real.pi * x) := by
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [hw, f, norm_smul, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, Complex.norm_ofNat, mul_pow, sq_abs]
    ring
  have r : ∫ x, ‖deriv a x‖ ^ 2 = p.effort := by simp only [d, Complex.norm_real, Real.norm_eq_abs, sq_abs, effort]
  have even : ∫ x, w x = 2 * ∫ x in Ioi 0, w x := by
    rw [← integral_comp_abs]
    refine integral_congr_ae (.of_forall fun x => ?_)
    rcases abs_choice x with h | h <;> simp only [h, hw, moved_neg, RCLike.norm_conj, neg_sq]
  rw [l, r, Measure.integral_comp_mul_left, even, smul_eq_mul, abs_of_pos (by positivity)] at key
  have s : p.absorbed ħ γ = ħ * γ * ∫ ν in Ioi 0, w ν := by
    rw [absorbed, ← integral_const_mul]
    exact integral_congr_ae (.of_forall fun ν => by simp only [hw]; ring)
  rw [s, ← key]
  field_simp

/-! ## The size -/

variable {X : Type*} [MeasurableSpace X] {area : Measure X} {h : X → V} {ħ η γ : ℝ}

/-- **THEOREM** (the size of the dissipation). Let `h x` be the strain at the place `x` of the horizon, and let `G = 1/4ħη`. What the oscillators of
the horizon absorb is the energy that crosses exactly when `γ` is `η/8π²` times the square of the strain, integrated over the area. -/
theorem size_iff (hκ : 0 < κ) (hG : 0 < G) (hħ : 0 < ħ) (hη : 0 < η) (e : G = 1 / (4 * ħ * η)) (hp : p.effort ≠ 0) :
    p.absorbed ħ γ = ∫ x, κ * (p.ripple hκ hG (h x)).heat 0 ∂area ↔ γ = η / (8 * Real.pi ^ 2) * ∫ x, ‖h x‖ ^ 2 ∂area := by
  have hπ := Real.pi_pos
  simp only [own_energy]
  rw [absorbed_eq, integral_mul_const, integral_div]
  set D := ∫ x, ‖h x‖ ^ 2 ∂area
  have k : D / (32 * Real.pi * G) = Real.pi * ħ * (η / (8 * Real.pi ^ 2) * D) := by rw [e]; field_simp; ring
  rw [k, mul_left_inj' hp]
  exact mul_right_inj' (by positivity)

end Push

/-- **THEOREM** (how fast a horizon decoheres a body). With that size, a body whose two branches strain the horizon differently by `h` decoheres at
least at the rate `κη/2π⁴` times the square of `h`, integrated over the area. -/
theorem decoherence_rate_ge {V X : Type*} [NormedAddCommGroup V] [MeasurableSpace X] {area : Measure X} {h : X → V} {η κ m₀ T : ℝ} (hη : 0 < η)
    (hκ : 0 < κ) (hm₀ : 0 < m₀) (hT : Real.pi / m₀ ≤ T) :
    ENNReal.ofReal (κ * η / (2 * Real.pi ^ 4) * (∫ x, ‖h x‖ ^ 2 ∂area) * T) ≤
      decoherence (friction (η / (8 * Real.pi ^ 2) * ∫ x, ‖h x‖ ^ 2 ∂area) κ m₀) T := by
  have hπ := Real.pi_pos
  have hD : 0 ≤ ∫ x, ‖h x‖ ^ 2 ∂area := integral_nonneg fun _ => by positivity
  have k := thermal_decoherence (γ := η / (8 * Real.pi ^ 2) * ∫ x, ‖h x‖ ^ 2 ∂area) (by positivity) hκ hm₀ hT
  refine le_of_eq_of_le (congrArg ENNReal.ofReal ?_) k
  field_simp
  ring

end

end DimensionalUnification.HorizonDissipation

#print axioms DimensionalUnification.HorizonDissipation.Push.exists_push
#print axioms DimensionalUnification.HorizonDissipation.Push.own_energy
#print axioms DimensionalUnification.HorizonDissipation.Push.area_grows
#print axioms DimensionalUnification.HorizonDissipation.Push.absorbed_eq
#print axioms DimensionalUnification.HorizonDissipation.Push.size_iff
#print axioms DimensionalUnification.HorizonDissipation.decoherence_rate_ge
