import DimensionalUnification.Hangs.Bind
import DimensionalUnification.Hangs.EnergyChange

/-!
# A prime mode is a harmonic oscillator, and it can mediate an interaction

`Bind` entangles two systems through a mode that both couple to, and it does not find that mode in the whole. This file shows that a prime mode is
one, with nothing added to it.

The levels `1, p, p², …` of one prime mode have the energies `0, log p, 2 log p, …`. They are evenly spaced and none is negative. So the mode is a
harmonic oscillator, with displacement operators and coherent states.
* `displace`, `displace_weyl`: a displacement keeps lengths and can be undone. Displacements add up to a phase, by Weyl's relation. That is what
  `Bind` asks of a shared mode (`shared`).
* `displace_spreads`: **a displacement takes the ground state to a superposition of every level of the mode.** So it is a step that spreads one
  energy over endlessly many. `EigenstateMaps` left such steps open. A displacement is not a change of the whole's states.
* `inWhole`, `inWhole_forward`: the mode sits in the forward whole, so in all of this energy is never negative.
* `evolution_rotates`, `evolution_rotates_displacement`: **the whole's own evolution rotates the mode in phase space**, at the frequency `log p`. In
  `Bind` this rotation was put in by hand.
* `evolution_closes_loop`: **so constant coupling closes the loop.** Displace the mode the same way four times, a quarter period apart. The mode
  returns to its state, whatever that was, and a geometric phase is left, by the square of the coupling strength. The rule is the same for every
  prime.

**What is known already.** The displacement operators are Weyl's (1927), and the coherent states are those of Schrödinger and Glauber. What is added
is where they sit in the prime whole, and that its evolution rotates them.

**What is taken.** That something couples to the mode, and that it does so at those four values of `t`. The sign of the phase goes with that: at
three quarters of a period between the displacements it is the other sign. **Not shown.** Why anything couples to a mode. With many modes at once
the periods have no common multiple, so there the loop need not close: `SharedModes` has what is then left. That a prime mode is the common mode of
`CommonMode`, or that this is gravity.
-/

namespace DimensionalUnification.PrimeOscillator

open MeasureTheory Function Filter
open DimensionalUnification.Whole DimensionalUnification.Levels DimensionalUnification.Bind
open DimensionalUnification.WholeMaking (Amp)
open DimensionalUnification.CommonMode (along)
open DimensionalUnification.NonnegativeEnergy (lev coef coef_lev phaseShift forward)
open DimensionalUnification.LineShift (phaseShift_lev)
open scoped ComplexConjugate InnerProductSpace Topology Nat

noncomputable section

/-! ## One mode and its levels -/

/-- The waves of one mode: so much of each of its levels. -/
abbrev Mode := lp (fun _ : ℕ => ℂ) 2

/-- The number state `k`: the mode with `k` quanta. -/
def number (k : ℕ) : Mode := lp.single 2 k 1

theorem number_orthonormal : Orthonormal ℂ number := by
  classical
  rw [orthonormal_iff_ite]
  intro j k
  rw [number, number, lp.inner_single_left]
  by_cases h : j = k
  · subst h; simp
  · simp [h]

theorem hasSum_number (x : Mode) : HasSum (fun k => x k • number k) x := by
  have hx := lp.hasSum_single (p := 2) (by simp) x
  have e : ∀ k, (lp.single 2 k (x k) : Mode) = x k • number k := fun k => by rw [number, ← lp.single_smul, smul_eq_mul, mul_one]
  simpa only [e] using hx

/-! ## Coherent states -/

/-- The amplitude of the level `k` in the coherent state `w`. -/
def coherentCoeff (w : ℂ) (k : ℕ) : ℂ := Complex.exp (-(‖w‖ ^ 2 / 2 : ℝ)) * (w ^ k / (Real.sqrt k ! : ℝ))

theorem sqrt_ne (k : ℕ) : ((Real.sqrt k ! : ℝ) : ℂ) ≠ 0 := by
  exact_mod_cast (Real.sqrt_pos.2 (by exact_mod_cast k.factorial_pos)).ne'

theorem sqrt_mul_self (k : ℕ) : ((Real.sqrt k ! : ℝ) : ℂ) * (Real.sqrt k ! : ℝ) = (k ! : ℂ) := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
  norm_num

theorem hasSum_exp (x : ℂ) : HasSum (fun k : ℕ => x ^ k / (k ! : ℂ)) (Complex.exp x) := by
  rw [Complex.exp_eq_exp_ℂ]
  exact NormedSpace.expSeries_div_hasSum_exp x

theorem coherentCoeff_mul (v w : ℂ) (k : ℕ) : coherentCoeff w k * conj (coherentCoeff v k) =
    Complex.exp (-(‖v‖ ^ 2 / 2 : ℝ) - (‖w‖ ^ 2 / 2 : ℝ)) * ((conj v * w) ^ k / (k ! : ℂ)) := by
  rw [coherentCoeff, coherentCoeff, map_mul, map_div₀, map_pow, Complex.conj_ofReal, ← Complex.exp_conj, map_neg, Complex.conj_ofReal, sub_eq_add_neg,
    Complex.exp_add, mul_pow, ← sqrt_mul_self]
  have := sqrt_ne k
  field_simp

theorem hasSum_overlap (v w : ℂ) : HasSum (fun k => coherentCoeff w k * conj (coherentCoeff v k))
    (Complex.exp (-(‖v‖ ^ 2 / 2 : ℝ) - (‖w‖ ^ 2 / 2 : ℝ) + conj v * w)) := by
  rw [Complex.exp_add]
  simp only [coherentCoeff_mul]
  exact (hasSum_exp _).mul_left _

/-- **The coherent state `w`**: the ground state displaced by `w`. -/
def coherent (w : ℂ) : Mode := ⟨coherentCoeff w, memℓp_gen (by
  have h := (hasSum_overlap w w).summable.norm
  refine h.congr fun k => ?_
  rw [norm_mul, RCLike.norm_conj, ENNReal.toReal_ofNat, Real.rpow_two, sq])⟩

theorem coherent_apply (w : ℂ) (k : ℕ) : coherent w k = coherentCoeff w k := rfl

theorem overlap (v w : ℂ) : ⟪coherent v, coherent w⟫_ℂ = Complex.exp (-(‖v‖ ^ 2 / 2 : ℝ) - (‖w‖ ^ 2 / 2 : ℝ) + conj v * w) :=
  (lp.hasSum_inner (coherent v) (coherent w)).unique (hasSum_overlap v w)

theorem coherent_zero : coherent 0 = number 0 := by
  refine lp.ext (funext fun k => ?_)
  rw [coherent_apply, coherentCoeff, number, lp.single_apply]
  cases k with
  | zero => simp
  | succ k => simp

/-- **The coherent states are total**: together they span the mode. -/
theorem coherent_total : (Submodule.span ℂ (Set.range coherent))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro x hx
  have h0 : ∀ w, ⟪x, coherent w⟫_ℂ = 0 := fun w => (Submodule.mem_orthogonal' _ _).1 hx _ (Submodule.subset_span ⟨w, rfl⟩)
  let a : ℕ → ℂ := fun k => conj (x k) / (Real.sqrt k ! : ℝ)
  have hs : ∀ w : ℂ, HasSum (fun k => w ^ k • a k) 0 := fun w => by
    have h1 := (lp.hasSum_inner x (coherent w)).mul_left (Complex.exp (-(‖w‖ ^ 2 / 2 : ℝ)))⁻¹
    rw [h0, mul_zero] at h1
    refine h1.congr_fun fun k => ?_
    show w ^ k • a k = (Complex.exp (-(‖w‖ ^ 2 / 2 : ℝ)))⁻¹ * (coherentCoeff w k * conj (x k))
    have := Complex.exp_ne_zero (-(‖w‖ ^ 2 / 2 : ℝ))
    rw [coherentCoeff, smul_eq_mul]
    simp only [a]
    field_simp
  have hp : HasFPowerSeriesAt (fun _ : ℂ => (0 : ℂ)) (FormalMultilinearSeries.ofScalars ℂ a) 0 :=
    hasFPowerSeriesAt_iff.2 (.of_forall fun w => by simpa using hs w)
  have hz := hp.eq_zero
  refine lp.ext (funext fun k => ?_)
  have h2 : a k = 0 := by
    have h3 : (FormalMultilinearSeries.ofScalars ℂ a).coeff k = 0 := by rw [hz]; rfl
    simpa using h3
  have h4 : conj (x k) = 0 := (div_eq_zero_iff.1 h2).resolve_right (sqrt_ne k)
  exact (map_eq_zero _).1 h4

theorem coherent_dense : Dense (Submodule.span ℂ (Set.range coherent) : Set Mode) :=
  Submodule.dense_iff_topologicalClosure_eq_top.2 ((Submodule.topologicalClosure_eq_top_iff).2 coherent_total)

theorem eq_of_coherent {S T : Mode →L[ℂ] Mode} (h : ∀ w, S (coherent w) = T (coherent w)) (x : Mode) : S x = T x := by
  have e : S = T := ContinuousLinearMap.ext_on coherent_dense fun y hy => by
    obtain ⟨w, rfl⟩ := hy
    exact h w
  rw [e]

/-- States with the overlaps of the coherent states are the images of these under a change that keeps lengths. -/
theorem exists_change {v : ℂ → Mode} (h : ∀ a b, ⟪v a, v b⟫_ℂ = ⟪coherent a, coherent b⟫_ℂ) :
    ∃ L : Mode →ₗᵢ[ℂ] Mode, ∀ w, L (coherent w) = v w := by
  have hd : DenseRange (Finsupp.linearCombination ℂ coherent) := by
    have h1 := coherent_dense
    rw [← Finsupp.range_linearCombination] at h1
    exact h1
  have hn : ∀ x, ‖Finsupp.linearCombination ℂ v x‖ = ‖Finsupp.linearCombination ℂ coherent x‖ := fun x => by
    rw [@norm_eq_sqrt_re_inner ℂ, @norm_eq_sqrt_re_inner ℂ]
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, sum_inner, inner_sum, inner_smul_left, inner_smul_right, h]
  refine ⟨(Finsupp.linearCombination ℂ v).extendOfIsometry hd hn, fun w => ?_⟩
  have h2 := LinearMap.extendOfIsometry_eq (Finsupp.linearCombination ℂ v) hd hn (Finsupp.single w 1)
  simpa using h2

/-! ## Displacements -/

theorem overlap_displaced (z v w : ℂ) :
    ⟪Complex.exp (symp z v * Complex.I) • coherent (z + v), Complex.exp (symp z w * Complex.I) • coherent (z + w)⟫_ℂ =
    ⟪coherent v, coherent w⟫_ℂ := by
  rw [inner_smul_left, inner_smul_right, overlap, overlap, ← Complex.exp_conj, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  rw [map_mul, Complex.conj_ofReal, Complex.conj_I]
  simp only [Complex.sq_norm, Complex.normSq_apply, symp]
  apply Complex.ext <;> simp <;> ring

/-- **The displacement operator.** -/
def displace (z : ℂ) : Mode →ₗᵢ[ℂ] Mode := (exists_change (overlap_displaced z)).choose

theorem displace_coherent (z w : ℂ) : displace z (coherent w) = Complex.exp (symp z w * Complex.I) • coherent (z + w) :=
  (exists_change (overlap_displaced z)).choose_spec w

/-- **THEOREM (Weyl's relation).** Displacements add, up to a phase. -/
theorem displace_weyl (z w : ℂ) (x : Mode) : displace z (displace w x) = Complex.exp (symp z w * Complex.I) • displace (z + w) x := by
  refine eq_of_coherent (S := (displace z).toContinuousLinearMap.comp (displace w).toContinuousLinearMap)
    (T := Complex.exp (symp z w * Complex.I) • (displace (z + w)).toContinuousLinearMap) (fun v => ?_) x
  simp only [ContinuousLinearMap.comp_apply, _root_.smul_apply, LinearIsometry.coe_toContinuousLinearMap, displace_coherent, map_smul, smul_smul,
    ← Complex.exp_add, symp_add, add_symp, add_assoc]
  congr 2
  push_cast
  ring

/-- **A prime mode can be shared**, as `Bind` asks. -/
def shared : Shared Mode := ⟨displace, displace_weyl⟩

/-- **THEOREM (a displacement spreads one energy over all of them).** Displaced at all, the ground state has some of every level of the mode. -/
theorem displace_spreads {z : ℂ} (hz : z ≠ 0) (k : ℕ) : displace z (number 0) k ≠ 0 := by
  rw [← coherent_zero, displace_coherent, symp_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_smul, add_zero, coherent_apply,
    coherentCoeff]
  exact mul_ne_zero (Complex.exp_ne_zero _) (div_ne_zero (pow_ne_zero _ hz) (sqrt_ne k))

/-! ## The mode in the whole -/

theorem prime_levels (p : Nat.Primes) : Orthonormal ℂ fun k : ℕ => (lev ((p : ℕ) ^ k) : Amp) := by
  classical
  rw [orthonormal_iff_ite]
  intro j k
  have h := coef_lev (pow_ne_zero j p.2.ne_zero) (pow_ne_zero k p.2.ne_zero)
  refine (show ⟪(lev ((p : ℕ) ^ j) : Amp), lev ((p : ℕ) ^ k)⟫_ℂ = _ from h).trans ?_
  simp only [Nat.pow_right_injective p.2.two_le |>.eq_iff]

/-- **The mode `p` in the whole**: with `k` quanta it is the level `p ^ k`. -/
def inWhole (p : Nat.Primes) : Mode →ₗᵢ[ℂ] Amp := (prime_levels p).orthogonalFamily.linearIsometry

theorem inWhole_number (p : Nat.Primes) (k : ℕ) : inWhole p (number k) = lev ((p : ℕ) ^ k) := by
  rw [inWhole, number, OrthogonalFamily.linearIsometry_apply_single]
  simp

/-- **It is in the forward whole**, where energy is never negative. -/
theorem inWhole_forward (p : Nat.Primes) (x : Mode) : inWhole p x ∈ forward := by
  have h := (hasSum_number x).mapL (inWhole p).toContinuousLinearMap
  refine (Submodule.isClosed_topologicalClosure _).mem_of_tendsto h (.of_forall fun s => Submodule.sum_mem _ fun k _ => ?_)
  show inWhole p (x k • number k) ∈ forward
  rw [map_smul, inWhole_number]
  exact forward.smul_mem _ (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨_, pow_ne_zero k p.2.ne_zero, rfl⟩))

/-! ## Time evolution rotates it -/

theorem rotated_number_orthonormal (a : ℝ) : Orthonormal ℂ fun k : ℕ => Complex.exp ((k * a : ℝ) * Complex.I) • number k := by
  refine ⟨fun k => by rw [norm_smul, Complex.norm_exp_ofReal_mul_I, number_orthonormal.1, one_mul], fun j k h => ?_⟩
  show ⟪Complex.exp ((j * a : ℝ) * Complex.I) • number j, Complex.exp ((k * a : ℝ) * Complex.I) • number k⟫_ℂ = 0
  rw [inner_smul_left, inner_smul_right, number_orthonormal.2 h, mul_zero, mul_zero]

/-- The rotation of phase space by `a`: the number state `k` gets the phase `k a`. -/
def rotate (a : ℝ) : Mode →ₗᵢ[ℂ] Mode := (rotated_number_orthonormal a).orthogonalFamily.linearIsometry

theorem rotate_number (a : ℝ) (k : ℕ) : rotate a (number k) = Complex.exp ((k * a : ℝ) * Complex.I) • number k := by
  show (rotated_number_orthonormal a).orthogonalFamily.linearIsometry (lp.single 2 k 1) = _
  rw [OrthogonalFamily.linearIsometry_apply_single]
  exact one_smul ℂ _

theorem coherentCoeff_rotated (a : ℝ) (w : ℂ) (k : ℕ) :
    coherentCoeff (Complex.exp (a * Complex.I) * w) k = coherentCoeff w k * Complex.exp ((k * a : ℝ) * Complex.I) := by
  have e : Complex.exp ((k * a : ℝ) * Complex.I) = Complex.exp (a * Complex.I) ^ k := by
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [coherentCoeff, coherentCoeff, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, mul_pow, e]
  ring

theorem rotate_coherent (a : ℝ) (w : ℂ) : rotate a (coherent w) = coherent (Complex.exp (a * Complex.I) * w) := by
  have h1 := (hasSum_number (coherent w)).mapL (rotate a).toContinuousLinearMap
  have h2 := hasSum_number (coherent (Complex.exp (a * Complex.I) * w))
  refine h1.unique (h2.congr_fun fun k => ?_)
  show rotate a (coherent w k • number k) = coherent (Complex.exp (a * Complex.I) * w) k • number k
  rw [map_smul, rotate_number, smul_smul, coherent_apply, coherent_apply, coherentCoeff_rotated]

/-- **THEOREM (rotating a displacement).** To displace and then rotate is to rotate and then displace in the rotated direction. -/
theorem rotate_displace (a : ℝ) (z : ℂ) (x : Mode) : rotate a (displace z x) = displace (Complex.exp (a * Complex.I) * z) (rotate a x) := by
  refine eq_of_coherent (S := (rotate a).toContinuousLinearMap.comp (displace z).toContinuousLinearMap)
    (T := (displace (Complex.exp (a * Complex.I) * z)).toContinuousLinearMap.comp (rotate a).toContinuousLinearMap) (fun v => ?_) x
  have h : symp (Complex.exp (a * Complex.I) * z) (Complex.exp (a * Complex.I) * v) = symp z v := by
    have h1 : Complex.exp (a * Complex.I) * conj (Complex.exp (a * Complex.I)) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I]
      norm_num
    rw [symp, symp, map_mul]
    congr 1
    linear_combination (z * conj v) * h1
  simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap, displace_coherent, map_smul, rotate_coherent, h, mul_add]

/-- **THEOREM (the whole's own evolution rotates the mode)**, at the frequency `log p`. -/
theorem evolution_rotates (p : Nat.Primes) (t : ℝ) (x : Mode) : along t (inWhole p x) = inWhole p (rotate (t * Real.log (p : ℕ)) x) := by
  have h1 := ((hasSum_number x).mapL (inWhole p).toContinuousLinearMap).mapL (along t).toContinuousLinearMap
  have h2 := ((hasSum_number x).mapL (rotate (t * Real.log (p : ℕ))).toContinuousLinearMap).mapL (inWhole p).toContinuousLinearMap
  refine h1.unique (h2.congr_fun fun k => ?_)
  show along t (inWhole p (x k • number k)) = inWhole p (rotate (t * Real.log (p : ℕ)) (x k • number k))
  have h3 : along t (lev ((p : ℕ) ^ k)) = level ((p : ℕ) ^ k) (flow t) • lev ((p : ℕ) ^ k) := phaseShift_lev (flow t) _
  rw [map_smul, map_smul, map_smul, map_smul, rotate_number, map_smul, inWhole_number, h3, level_flow (pow_ne_zero k p.2.ne_zero)]
  congr 3
  push_cast
  rw [Real.log_pow]
  push_cast
  ring

/-- **THEOREM (and it rotates every displacement).** -/
theorem evolution_rotates_displacement (p : Nat.Primes) (t : ℝ) (z : ℂ) (x : Mode) : along t (inWhole p (displace z x)) =
    inWhole p (displace (Complex.exp ((t * Real.log (p : ℕ) : ℝ) * Complex.I) * z) (rotate (t * Real.log (p : ℕ)) x)) := by
  rw [evolution_rotates, rotate_displace]

/-! ## Constant coupling closes the loop -/

/-- A quarter of the period of the mode `p`. -/
def quarter (p : Nat.Primes) : ℝ := Real.pi / 2 / Real.log (p : ℕ)

theorem quarter_mul (p : Nat.Primes) : quarter p * Real.log (p : ℕ) = Real.pi / 2 :=
  div_mul_cancel₀ _ (Real.log_pos (by exact_mod_cast p.2.one_lt)).ne'

theorem rotate_quarter (z : ℂ) (x : Mode) : rotate (Real.pi / 2) (displace z x) = displace (Complex.I * z) (rotate (Real.pi / 2) x) := by
  rw [rotate_displace]
  congr 2
  push_cast
  rw [Complex.exp_pi_div_two_mul_I]

/-- Rotations add. -/
theorem rotate_rotate (a b : ℝ) (x : Mode) : rotate a (rotate b x) = rotate (a + b) x := by
  refine eq_of_coherent (S := (rotate a).toContinuousLinearMap.comp (rotate b).toContinuousLinearMap) (T := (rotate (a + b)).toContinuousLinearMap)
    (fun w => ?_) x
  show rotate a (rotate b (coherent w)) = rotate (a + b) (coherent w)
  rw [rotate_coherent, rotate_coherent, rotate_coherent, ← mul_assoc, ← Complex.exp_add]
  congr 3
  push_cast
  ring

/-- Four quarter turns are none. -/
theorem rotate_four_quarters (x : Mode) : (rotate (Real.pi / 2))^[4] x = x := by
  show rotate (Real.pi / 2) (rotate (Real.pi / 2) (rotate (Real.pi / 2) (rotate (Real.pi / 2) x))) = x
  rw [rotate_rotate, rotate_rotate, rotate_rotate, show Real.pi / 2 + Real.pi / 2 + Real.pi / 2 + Real.pi / 2 = 2 * Real.pi by ring]
  refine eq_of_coherent (S := (rotate (2 * Real.pi)).toContinuousLinearMap) (T := ContinuousLinearMap.id ℂ Mode) (fun w => ?_) x
  show rotate (2 * Real.pi) (coherent w) = coherent w
  rw [rotate_coherent]
  push_cast
  rw [Complex.exp_two_pi_mul_I, one_mul]

/-- The four displacements in the rotating frame. -/
theorem four_area (d : ℂ) : area [d, Complex.I * d, -d, -Complex.I * d] = -(2 * ‖d‖ ^ 2) := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [area, symp]
  ring

/-- `Shared.constant_coupling` for a mode that rotates the other way. -/
theorem constant_coupling_ahead {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (C : Shared E) {T : E →ₗᵢ[ℂ] E}
    (ahead : ∀ z x, T (C.displace z x) = C.displace (Complex.I * z) (T x)) (d : ℂ) (e : ℝ) (x : E) :
    (fun y => C.displace (e * d) (T y))^[4] x = Complex.exp ((e ^ 2 * -(2 * ‖d‖ ^ 2) : ℝ) * Complex.I) • T^[4] x := by
  have closed : [d, Complex.I * d, -d, -Complex.I * d].sum = 0 := by simp
  rw [← four_area, ← C.loop_phase closed e]
  simp only [iterate_succ, iterate_zero, comp_apply, id_eq, ahead, Shared.go, coupled, List.map_cons, List.map_nil]
  have i2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  congr 2
  · ring_nf
  congr 2
  · linear_combination (e * d) * i2
  congr 1
  linear_combination (Complex.I * e * d) * i2

/-- **THEOREM (constant coupling closes the loop).** Displace the mode `p` with coupling strength `e`, the same way four times, and let the whole's
own evolution run for a quarter period before each. The mode returns to its state, whatever that was. A geometric phase is left, by the square of
`e`. `coupling` is any change of waves that displaces the mode. -/
theorem evolution_closes_loop (p : Nat.Primes) (d : ℂ) (e : ℝ) {coupling : Amp → Amp}
    (h : ∀ x, coupling (inWhole p x) = inWhole p (displace (e * d) x)) (x : Mode) :
    (fun y => coupling (along (quarter p) y))^[4] (inWhole p x) = Complex.exp ((e ^ 2 * -(2 * ‖d‖ ^ 2) : ℝ) * Complex.I) • inWhole p x := by
  have hs : Semiconj (inWhole p) (fun y => displace (e * d) (rotate (Real.pi / 2) y)) (fun y => coupling (along (quarter p) y)) := fun y => by
    show inWhole p (displace (e * d) (rotate (Real.pi / 2) y)) = coupling (along (quarter p) (inWhole p y))
    rw [evolution_rotates, quarter_mul, h]
  rw [← (hs.iterate_right 4) x, ← map_smul]
  refine congrArg (inWhole p) ((constant_coupling_ahead shared rotate_quarter d e x).trans ?_)
  rw [rotate_four_quarters]

end

end DimensionalUnification.PrimeOscillator

#print axioms DimensionalUnification.PrimeOscillator.coherent_total
#print axioms DimensionalUnification.PrimeOscillator.displace_weyl
#print axioms DimensionalUnification.PrimeOscillator.displace_spreads
#print axioms DimensionalUnification.PrimeOscillator.inWhole_forward
#print axioms DimensionalUnification.PrimeOscillator.rotate_displace
#print axioms DimensionalUnification.PrimeOscillator.evolution_rotates
#print axioms DimensionalUnification.PrimeOscillator.evolution_rotates_displacement
#print axioms DimensionalUnification.PrimeOscillator.evolution_closes_loop
