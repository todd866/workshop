import Mathlib

/-! Geometry and scalar steps of the late field algebra argument.
See CLOCK_MASS_TRACE.md for the field representation and analytic inputs. -/
namespace ClockMassTrace
noncomputable section
open Real MeasureTheory Filter Topology

theorem backward_support {d q c : ℝ} (t : ℕ → ℝ) (ht : Tendsto t atTop (𝓝 0))
    (h : ∀ n, d ≤ q - t n + c*t n) : d ≤ q := by
  have hh := (tendsto_const_nhds (x := q) |>.sub ht).add (ht.const_mul c)
  simpa using ge_of_tendsto hh (Eventually.of_forall h)

theorem null_trace {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {K : Set X} (hk : μ K = 0) (f : X → ℂ) (h : ∀ x ∉ K, f x = 0) :
    f =ᵐ[μ] 0 := by
  have ha : ∀ᵐ x ∂μ, x ∉ K := by rw [ae_iff]; simpa
  filter_upwards [ha] with x hx
  exact h x hx

theorem two_phases {a b c s : ℝ} (h : c^2+s^2=1)
    (hx : a*c+b*s=0) (hy : b*c-a*s=0) : a=0 ∧ b=0 := by
  constructor
  · linarith only [congrArg (fun z => z*c) hx, congrArg (fun z => z*s) hy,
      congrArg (fun z => a*z) h]
  · linarith only [congrArg (fun z => z*s) hx, congrArg (fun z => z*c) hy,
      congrArg (fun z => b*z) h]

theorem common_phase (a b : ℝ) (z : ℂ) :
    (star ((a:ℂ)*z)*((b:ℂ)*z)).im = 0 := by
  simp [Complex.mul_im, Complex.mul_re]
  ring

/-- Dominated convergence for the squared norm of a Fourier multiplier. -/
theorem multiplier_decay {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {g : X → ℝ} (hg : Integrable g μ) (hg0 : ∀ x, 0 ≤ g x)
    (m : ℕ → X → ℝ) {B : ℝ}
    (hm : ∀ n, AEStronglyMeasurable (m n) μ)
    (hb : ∀ n x, |m n x| ≤ B)
    (ht : ∀ᵐ x ∂μ, Tendsto (fun n => m n x) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, (m n x)^2*g x ∂μ) atTop (𝓝 0) := by
  have h : Tendsto (fun n => ∫ x, (m n x)^2*g x ∂μ) atTop
      (𝓝 (∫ _ : X, (0:ℝ) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => B^2*g x)
      (fun n => ((hm n).pow 2).mul hg.aestronglyMeasurable) (hg.const_mul (B^2)) ?_ ?_
    · intro n
      filter_upwards with x
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hg0 x))]
      exact mul_le_mul_of_nonneg_right (by
        simpa using pow_le_pow_left₀ (abs_nonneg _) (hb n x) 2) (hg0 x)
    · filter_upwards [ht] with x hx
      simpa using (hx.pow 2).mul_const (g x)
  simpa using h

/-- Thin tube at radius exp(-n). Convergence of the weighted squared
norm b, not merely its boundedness, excludes equality. -/
theorem critical_zero {ν s C limit : ℝ} (hs : s ≤ 3-2*ν)
    (p b : ℕ → ℝ) (hp : Tendsto p atTop (𝓝 limit)) (hb : Tendsto b atTop (𝓝 0))
    (hn : ∀ n, 0 ≤ C*b n)
    (hc : ∀ n, (p n)^2 ≤ C*b n * exp ((s-3+2*ν)*n)) :
    limit = 0 := by
  have hu (n : ℕ) : (p n)^2 ≤ C*b n := by
    refine (hc n).trans (mul_le_of_le_one_right (hn n) ?_)
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (by linarith) (Nat.cast_nonneg n))
  have hh := le_of_tendsto_of_tendsto (hp.pow 2) (hb.const_mul C) (Eventually.of_forall hu)
  nlinarith

theorem trace_sum {s Δ C : ℝ} (hs : 2*Δ < s) {u : ℕ → ℝ}
    (hn : ∀ n, 0 ≤ u n)
    (hu : ∀ n, u n ≤ C*exp ((2*Δ-s)*n)) : Summable u := by
  have hg := summable_geometric_of_lt_one (exp_pos (2*Δ-s)).le
    (Real.exp_lt_one_iff.mpr (by linarith))
  apply Summable.of_nonneg_of_le hn _ (hg.mul_left C)
  intro n
  simpa [mul_comm (2*Δ-s) (n:ℝ), Real.exp_nat_mul] using hu n

def cutoff (s : ℝ) := s*(6-s)/4

theorem threshold {Δ s M : ℝ} (hd : Δ < 3/2) (hs : s ≤ 3)
    (hm : M=Δ*(3-Δ)) : 2*Δ < s ↔ M < cutoff s := by
  have hp : 0 < 6-s-2*Δ := by linarith
  have he : 4*(cutoff s-M) = (s-2*Δ)*(6-s-2*Δ) := by unfold cutoff; rw [hm]; ring
  constructor <;> intro h <;> nlinarith

theorem examples : cutoff 0 = 0 ∧ cutoff 1 = 5/4 ∧ cutoff 2 = 2 ∧
    cutoff (3/2) = 27/16 := by norm_num [cutoff]

/-- Varying the test at every scale cannot maintain a margin on compact
nested effect sets unless a single effect in their intersection attains it. -/
theorem tail_margin {X : Type*} [TopologicalSpace X] (S : ℕ → Set X)
    (hs : ∀ n, S (n+1) ⊆ S n) (hk : IsCompact (S 0)) (hc : ∀ n, IsClosed (S n))
    (f : X → ℝ) (hf : Continuous f) (m : ℝ)
    (h : ∀ n, ∃ x ∈ S n, m ≤ f x) : ∃ x ∈ ⋂ n, S n, m ≤ f x := by
  let T := fun n => S n ∩ {x | m ≤ f x}
  have hd : ∀ n, T (n+1) ⊆ T n := fun n _ hx => ⟨hs n hx.1, hx.2⟩
  have he : ∀ n, (T n).Nonempty := by
    intro n
    obtain ⟨x,hx,hv⟩ := h n
    exact ⟨x,hx,hv⟩
  have hp : IsClosed {x | m ≤ f x} := isClosed_le continuous_const hf
  obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    T hd he (hk.inter_right hp) (fun n => (hc n).inter hp)
  exact ⟨x, Set.mem_iInter.mpr (fun n => (Set.mem_iInter.mp hx n).1),
    (Set.mem_iInter.mp hx 0).2⟩

/-- Strong approximation at arbitrarily late times gives membership
in every closed real one-particle space. -/
theorem late_member {X : Type*} [TopologicalSpace X] {S : ℕ → Set X}
    (hc : ∀ n, IsClosed (S n)) {u : ℕ → X} {x : X} (hu : Tendsto u atTop (𝓝 x))
    (h : ∀ n, ∀ᶠ k in atTop, u k ∈ S n) : x ∈ ⋂ n, S n :=
  Set.mem_iInter.mpr (fun n => (hc n).mem_of_tendsto hu (h n))

theorem trace_index {M ν : ℝ} (hm : ν^2 = 9/4-M) :
    M=(3/2-ν)*(3-(3/2-ν)) := by linarith

theorem spherical_integral {Δ : ℝ} (hd : Δ < 1) :
    (∫ r in (0:ℝ)..2, r ^ (1-2*Δ) / 2) = (2:ℝ)^(-2*Δ)/(1-Δ) := by
  have h : 0 < 1-2*Δ+1 := by linarith
  rw [intervalIntegral.integral_div, integral_rpow (Or.inl (by linarith : -1 < 1-2*Δ)),
    Real.zero_rpow h.ne', sub_zero]
  have he : (2:ℝ)^(1-2*Δ+1) = 4*(2:ℝ)^(-2*Δ) := by
    rw [show 1-2*Δ+1 = 2+ -2*Δ by ring, Real.rpow_add (by norm_num)]
    norm_num
  rw [he]
  have h1 : 0 < 1-Δ := by linarith
  field_simp
  ring

def covariance (ν Δ : ℝ) := Real.Gamma ν * Real.Gamma Δ / (4*π^2*√π)

theorem sphere_at_ring_endpoint :
    covariance 1 (1/2) * ((2:ℝ)^(-2*(1/2:ℝ))/(1-1/2)) = 1/(4*π^2) := by
  unfold covariance
  rw [Real.Gamma_one, Real.Gamma_one_half_eq, show -2*(1/2:ℝ) = -1 by norm_num,
    Real.rpow_neg (by norm_num), Real.rpow_one]
  field_simp
  ring

theorem kernel_excess {x p : ℝ} (hx : 0 ≤ x) (hp : 0 ≤ p) (hu : p ≤ 1) :
    1 ≤ (1+x)^p ∧ (1+x)^p ≤ 1+x^p := by
  constructor
  · exact Real.one_le_rpow (by linarith) hp
  · simpa using Real.rpow_add_le_add_rpow (by norm_num : (0:ℝ) ≤ 1) hx hp hu

/-- Small support controls shot noise if the set is above threshold. -/
theorem readout_noise {n : ℕ} (w : Fin n → ℝ) {d : ℝ}
    (hn : ∀ i, 0 ≤ w i) (hm : ∀ i, w i ≤ d) (hs : ∑ i, w i = 1) :
    ∑ i, w i^2 ≤ d := by
  calc
    _ ≤ ∑ i, d*w i := Finset.sum_le_sum fun i _ => by
      rw [sq]; exact mul_le_mul_of_nonneg_right (hm i) (hn i)
    _ = _ := by rw [← Finset.mul_sum, hs, mul_one]

theorem mesh_error {s Δ : ℝ} (hs : 2*Δ < s) (C : ℝ) :
    Tendsto (fun n : ℕ => C*exp ((2*Δ-s)*n)) atTop (𝓝 0) := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one (exp_pos (2*Δ-s)).le
    (Real.exp_lt_one_iff.mpr (by linarith))
  simpa [mul_comm (2*Δ-s) (_:ℝ), Real.exp_nat_mul] using h.const_mul C

/-- At or below the trace threshold, the entire mollified pairing goes
to zero, given the tube Cauchy estimate and the Fourier multiplier bound. -/
theorem tube_exclusion {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {g : X → ℝ} (hg : Integrable g μ) (hg0 : ∀ x, 0 ≤ g x)
    (m : ℕ → X → ℝ) {B : ℝ} (hm : ∀ n, AEStronglyMeasurable (m n) μ)
    (hb : ∀ n x, |m n x| ≤ B)
    (ht : ∀ᵐ x ∂μ, Tendsto (fun n => m n x) atTop (𝓝 0))
    {ν s C limit : ℝ} (hs : s ≤ 3-2*ν) (hp : 0 ≤ C)
    (p : ℕ → ℝ) (hl : Tendsto p atTop (𝓝 limit))
    (hc : ∀ n, (p n)^2 ≤ C*(∫ x, (m n x)^2*g x ∂μ)*exp ((s-3+2*ν)*n)) :
    limit = 0 := by
  refine critical_zero hs p _ hl (multiplier_decay hg hg0 m hm hb ht) ?_ hc
  exact fun n => mul_nonneg hp (integral_nonneg (fun x => mul_nonneg (sq_nonneg _) (hg0 x)))

/-- Integrating the excess term in Euler's representation yields
the mass-two bound. -/
theorem excess_integral {Δ R : ℝ} (hd : Δ < 1) (hr : 0 ≤ R) :
    (2-Δ)*(∫ w in (0:ℝ)..R, (1+w)^(Δ-3)) = 1-(1+R)^(Δ-2) := by
  have hx (x : ℝ) (h : x ∈ Set.uIcc 0 R) : 0 < 1+x := by
    rw [Set.uIcc_of_le hr] at h
    linarith [h.1]
  have hf (x : ℝ) (h : x ∈ Set.uIcc 0 R) :
      HasDerivAt (fun w => (1+w)^(Δ-2)/(Δ-2)) ((1+x)^(Δ-3)) x := by
    have hn : Δ-2 ≠ 0 := by linarith
    convert ((((hasDerivAt_id' x).const_add 1).rpow_const
      (Or.inl (hx x h).ne' : 1+x ≠ 0 ∨ 1 ≤ Δ-2)).div_const (Δ-2)) using 1
    rw [show Δ-2-1 = Δ-3 by ring]
    field_simp
  have hi : ContinuousOn (fun w : ℝ => (1+w)^(Δ-3)) (Set.uIcc 0 R) := by
    exact (continuousOn_const.add continuousOn_id).rpow_const (fun x h => Or.inl (hx x h).ne')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hf hi.intervalIntegrable, add_zero,
    Real.one_rpow]
  have hn : Δ-2 ≠ 0 := by linarith
  field_simp
  ring

theorem regular_kernel {x y Δ : ℝ} (hx : 0 < x) (hy : 0 < y) :
    x^(-2*Δ)*y^(1-Δ) = x^(-2:ℝ)*(x^2*y)^(1-Δ) := by
  rw [Real.mul_rpow (by positivity) hy.le, ← Real.rpow_natCast_mul hx.le, ← mul_assoc,
    ← Real.rpow_add hx]
  push_cast
  congr 2
  ring

/-- The two terms in the Euler bracket after the distance substitution. -/
theorem euler_bound {w z Δ : ℝ} (hw : 0 < w) (hz : 0 < z)
    (hd : 0 < Δ) (hu : Δ < 1) :
    w^(Δ-1) ≤ w^(Δ-1)*(1+w/z)^(1-Δ) ∧
    w^(Δ-1)*(1+w/z)^(1-Δ) ≤ w^(Δ-1)+z^(Δ-1) := by
  obtain ⟨h1,h2⟩ := kernel_excess (div_nonneg hw.le hz.le)
    (sub_nonneg.mpr hu.le) (by linarith : 1-Δ ≤ 1)
  constructor
  · exact le_mul_of_one_le_right (by positivity) h1
  · have h := mul_le_mul_of_nonneg_left h2 (Real.rpow_pos_of_pos hw (Δ-1)).le
    rw [mul_add, mul_one, Real.div_rpow hw.le hz.le, ← mul_div_assoc,
      ← Real.rpow_add hw, show Δ-1+(1-Δ) = 0 by ring, Real.rpow_zero, one_div,
      ← Real.rpow_neg hz.le, show -(1-Δ) = Δ-1 by ring] at h
    exact h

/-- Candidate geometry of intermediate dimension. -/
theorem split_geometry {M : ℝ} (h1 : 5/4 ≤ M) (h2 : M < 2) :
    ¬ M < cutoff 1 ∧ M < cutoff 2 := by
  unfold cutoff
  constructor <;> linarith

/-- A radial kick with signed overlap L needs enough kinetic energy.
The hypotheses allow any square integrable weighted profiles. -/
theorem kick_cauchy {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (v w : X → ℝ) (h1 : Integrable (fun x => v x ^ 2) μ)
    (h2 : Integrable (fun x => w x ^ 2) μ)
    (h3 : Integrable (fun x => v x * w x) μ)
    {L D E : ℝ} (hi : 0 < D)
    (hL : (∫ x, v x * w x ∂μ) = L)
    (hI : (∫ x, w x ^ 2 ∂μ) = D)
    (hE : (∫ x, v x ^ 2 ∂μ) = E) : L^2 ≤ E*D := by
  have ha : 0 ≤ ∫ x, D^2 * (v x ^ 2) - (2*D*L) * (v x*w x) + L^2 * (w x ^ 2) ∂μ := by
    apply integral_nonneg
    intro x
    convert sq_nonneg (D*v x-L*w x) using 1
    ring
  have hs : Integrable (fun x => D^2 * (v x ^ 2) - (2*D*L) * (v x*w x)) μ :=
    (h1.const_mul (D^2)).sub (h3.const_mul (2*D*L))
  rw [integral_add hs (h2.const_mul (L^2)),
      integral_sub (h1.const_mul (D^2)) (h3.const_mul (2*D*L)), integral_const_mul, integral_const_mul,
      integral_const_mul, hL, hI, hE] at ha
  apply le_of_mul_le_mul_left _ hi
  linarith

theorem kick_integral {a : ℝ} (ha : 0 ≤ a) (hu : a ≤ 1) :
    (∫ r in (0:ℝ)..a, (√(2*r-r^2))^2) = a^2-a^3/3 := by
  have hs : (∫ r in (0:ℝ)..a, (√(2*r-r^2))^2) = ∫ r in (0:ℝ)..a, 2*r-r^2 := by
    apply intervalIntegral.integral_congr
    intro r hr
    rw [Set.uIcc_of_le ha] at hr
    exact Real.sq_sqrt (by nlinarith [hr.1,hr.2])
  rw [hs, intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul, integral_id, integral_pow]
  norm_num
  ring

theorem radial_price {a E A : ℝ} (ha : 0 < a) (hu : a ≤ 1)
    (h : (π*A)^2 ≤ E/(2*π)*(a^2-a^3/3)) :
    2*π^3*A^2/(a^2-a^3/3) ≤ E := by
  have hp : 0 < a^2-a^3/3 := by
    rw [show a^2-a^3/3 = a^2*(1-a/3) by ring]
    exact mul_pos (by positivity) (by linarith)
  rw [div_le_iff₀ hp]
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < 2*π)] at h
  linarith

theorem half_radius {a : ℝ} (ha : 0 < a) (hu : a ≤ 1) :
    3 < (a^2-a^3/3)/((a/2)^2-(a/2)^3/3) ∧
    (a^2-a^3/3)/((a/2)^2-(a/2)^3/3) < 4 := by
  have hp : 0 < (a/2)^2-(a/2)^3/3 := by
    rw [show (a/2)^2-(a/2)^3/3 = a^2*(6-a)/24 by ring]
    have : 0 < 6-a := by linarith
    positivity
  rw [lt_div_iff₀ hp, div_lt_iff₀ hp]
  constructor
  · have : 0 < a^2*(6-5*a) := mul_pos (by positivity) (by linarith)
    linarith
  · linarith [show 0 < a^3 by positivity]

/-- Conditional opportunity model. D is a radius factor, not a duration.
An exponential energy tail transforms the energy price into a power law. -/
theorem access_law {D B p : ℝ} (j : ℕ) (hD : 0 < D)
    (he : B = D * (p * log ((j:ℝ)+2))) :
    exp (-(B/D)) = 1 / ((j:ℝ)+2)^p := by
  have h : 0 < (j:ℝ)+2 := by positivity
  rw [he, mul_div_cancel_left₀ _ hD.ne', Real.exp_neg, one_div,
    Real.rpow_def_of_pos h, mul_comm p]

theorem opportunity_pair {D B : ℝ} (j : ℕ) (hD : 0 < D)
    (he : B = D * log ((j:ℝ)+2)) :
    exp (-(B/D)) = 1 / ((j:ℝ)+2) ∧
    exp (-(B/(D/2))) = 1 / ((j:ℝ)+2)^2 := by
  constructor
  · simpa using access_law (p := 1) j hD (by simpa using he)
  · have hp := access_law (B := B) (p := 2) j (half_pos hD) (by rw [he]; ring)
    simpa using hp

end
end ClockMassTrace
#print axioms ClockMassTrace.backward_support
#print axioms ClockMassTrace.null_trace
#print axioms ClockMassTrace.two_phases
#print axioms ClockMassTrace.common_phase
#print axioms ClockMassTrace.multiplier_decay
#print axioms ClockMassTrace.critical_zero
#print axioms ClockMassTrace.trace_sum
#print axioms ClockMassTrace.threshold
#print axioms ClockMassTrace.examples
#print axioms ClockMassTrace.tail_margin
#print axioms ClockMassTrace.late_member
#print axioms ClockMassTrace.trace_index
#print axioms ClockMassTrace.spherical_integral
#print axioms ClockMassTrace.sphere_at_ring_endpoint
#print axioms ClockMassTrace.kernel_excess
#print axioms ClockMassTrace.readout_noise
#print axioms ClockMassTrace.mesh_error
#print axioms ClockMassTrace.tube_exclusion
#print axioms ClockMassTrace.excess_integral
#print axioms ClockMassTrace.regular_kernel
#print axioms ClockMassTrace.euler_bound
#print axioms ClockMassTrace.split_geometry
#print axioms ClockMassTrace.kick_cauchy
#print axioms ClockMassTrace.kick_integral
#print axioms ClockMassTrace.radial_price
#print axioms ClockMassTrace.half_radius
#print axioms ClockMassTrace.access_law
#print axioms ClockMassTrace.opportunity_pair
