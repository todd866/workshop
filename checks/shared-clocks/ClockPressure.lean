import Mathlib

/-! The fourth Stieltjes kernel determines a compact measure from any open
window beyond its support, even in the presence of an unknown constant.
For a signed difference, apply the result to its two Jordan parts. -/
namespace ClockPressure
open MeasureTheory Set Filter Topology
noncomputable section

abbrev Span (M : ℝ) := Set.Icc (0:ℝ) M
variable {M t : ℝ} (μ ν : Measure (Span M)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]

def moment (m : Measure (Span M)) (n : ℕ) (u : ℝ) :=
  ∫ s, ((u - (s:ℝ))⁻¹)^n ∂m

theorem continuous_kernel (ht : M < t) (n : ℕ) :
    Continuous (fun s : Span M => ((t - (s:ℝ))⁻¹)^n) := by
  exact ((continuous_const.sub continuous_subtype_val).inv₀
    (fun s => (sub_pos.mpr (s.property.2.trans_lt ht)).ne')).pow n

theorem moment_deriv (ht : M < t) (n : ℕ) :
    HasDerivAt (moment μ (n+1)) (-((n:ℝ)+1)*moment μ (n+2) t) t := by
  let F := fun (u : ℝ) (s : Span M) => ((u - (s:ℝ))⁻¹)^(n+1)
  let G := fun (u : ℝ) (s : Span M) => -((n:ℝ)+1)*((u - (s:ℝ))⁻¹)^(n+2)
  let d := (t-M)/2
  have hd : 0 < d := by unfold d; linarith
  have hs : Ioi (M+d) ∈ 𝓝 t := Ioi_mem_nhds (by unfold d; linarith)
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μ) (F := F) (F' := G) hs (by
      filter_upwards [Ioi_mem_nhds ht] with u hu
      exact (continuous_kernel hu _).aestronglyMeasurable)
    ((continuous_kernel ht _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ((continuous_const.mul (continuous_kernel ht _)).aestronglyMeasurable)
    (by
      filter_upwards with s
      intro u hu
      have hle : d ≤ u - s.val := by
        change M+d < u at hu
        linarith [s.property.2]
      have hp := hd.trans_le hle
      unfold G
      rw [norm_mul, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity : 0 < (n:ℝ)+1),
        Real.norm_eq_abs, abs_of_pos (by positivity)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
        (inv_anti₀ hd hle) _) (by positivity))
    (integrable_const (((n:ℝ)+1)*(d⁻¹)^(n+2))) (by
      filter_upwards with s
      intro u hu
      have hp : 0 < u - s.val := by
        change M+d < u at hu
        linarith [s.property.2]
      have h := (((hasDerivAt_id' u).sub_const s.val).fun_inv hp.ne').fun_pow (n+1)
      unfold F G
      convert h using 1
      simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, pow_add, pow_two]
      field_simp)
  have e := h.2
  unfold G at e
  rw [integral_const_mul] at e
  exact e

theorem lift_window (ht : M < t) (n : ℕ) {b : ℝ}
    (eq : moment μ (n+1) =ᶠ[𝓝 t] fun u => moment ν (n+1) u + b) :
    moment μ (n+2) =ᶠ[𝓝 t] moment ν (n+2) := by
  filter_upwards [eq.eventuallyEq_nhds, Ioi_mem_nhds ht] with u hu huM
  have e := (moment_deriv μ huM n).unique
    (((moment_deriv ν huM n).add_const b).congr_of_eventuallyEq hu)
  exact mul_left_cancel₀ (neg_ne_zero.mpr (by positivity : (n:ℝ)+1 ≠ 0)) e

theorem window_moments (ht : M < t) {b : ℝ}
    (eq : moment μ 4 =ᶠ[𝓝 t] fun u => moment ν 4 u + b) (n : ℕ) :
    moment μ (5+n) =ᶠ[𝓝 t] moment ν (5+n) := by
  induction n with
  | zero => exact lift_window μ ν ht 3 eq
  | succ n ih =>
    rw [show 5+n.succ = (4+n)+2 by omega]
    apply lift_window μ ν ht (4+n) (b := 0)
    simpa only [add_zero, show 4+n+1 = 5+n by omega] using ih

theorem map_int (f : C(Span M,ℝ)) : Integrable (fun s => f s) μ :=
  f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem map_cont : Continuous (fun f : C(Span M,ℝ) => ∫ s, f s ∂μ) := by
  apply LipschitzWith.continuous (K := (⟨μ.real univ, measureReal_nonneg⟩ : NNReal))
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro f g
  rw [dist_eq_norm, dist_eq_norm, ← integral_sub (map_int μ f) (map_int μ g), mul_comm]
  exact norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall
    (fun s => (f-g).norm_coe_le_norm s))

theorem weighted_integrals (ht : M < t) (eq : ∀ n, moment μ (5+n) t = moment ν (5+n) t)
    (f : C(Span M,ℝ)) :
    ∫ s, ((t - (s:ℝ))⁻¹)^5 * f s ∂μ = ∫ s, ((t - (s:ℝ))⁻¹)^5 * f s ∂ν := by
  let Y : C(Span M,ℝ) := ⟨fun s => (t - (s:ℝ))⁻¹,
    by simpa using continuous_kernel ht 1⟩
  let A := Algebra.adjoin ℝ ({Y} : Set C(Span M,ℝ))
  have sep : A.SeparatesPoints := by
    intro a b h
    refine ⟨Y, ⟨Y, Algebra.subset_adjoin (Set.mem_singleton _), rfl⟩, ?_⟩
    intro e
    change (t-a.val)⁻¹ = (t-b.val)⁻¹ at e
    exact h (Subtype.ext (sub_right_inj.mp (inv_injective e)))
  let B := {g : C(Span M,ℝ) | (∫ s, (Y^5 * g) s ∂μ) = (∫ s, (Y^5 * g) s ∂ν)}
  have closed : IsClosed B :=
    isClosed_eq ((map_cont μ).comp (continuous_const.mul continuous_id'))
      ((map_cont ν).comp (continuous_const.mul continuous_id'))
  have contained : (A : Set C(Span M,ℝ)) ⊆ B := by
    intro g hg
    change g ∈ Algebra.adjoin ℝ ({Y} : Set C(Span M,ℝ)) at hg
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hg
    obtain ⟨p,rfl⟩ := hg
    change (∫ s, (Y^5 * Polynomial.aeval Y p) s ∂μ) =
      ∫ s, (Y^5 * Polynomial.aeval Y p) s ∂ν
    induction p using Polynomial.induction_on' with
    | add p q h1 h2 =>
      rw [map_add, mul_add]
      simp only [ContinuousMap.add_apply]
      rw [integral_add (map_int μ _) (map_int μ _), integral_add (map_int ν _) (map_int ν _),
        h1, h2]
    | monomial n a =>
      rw [Polynomial.aeval_monomial, mul_left_comm, ← pow_add]
      change (∫ s, a * (Y^(5+n)) s ∂μ) = ∫ s, a * (Y^(5+n)) s ∂ν
      rw [integral_const_mul, integral_const_mul]
      simp only [ContinuousMap.pow_apply]
      exact congrArg (a * ·) (eq n)
  have hf : f ∈ closure (A : Set C(Span M,ℝ)) :=
    ContinuousMap.continuousMap_mem_subalgebra_closure_of_separatesPoints A sep f
  have e := closure_minimal contained closed hf
  change (∫ s, (Y^5 * f) s ∂μ) = (∫ s, (Y^5 * f) s ∂ν) at e
  simp only [ContinuousMap.mul_apply, ContinuousMap.pow_apply] at e
  exact e

/-- No time limit or analytic continuation is needed. Repeated derivatives
on one open window give the moments of a strictly positive reweighting. -/
theorem window_unique (ht : M < t) {b : ℝ}
    (eq : moment μ 4 =ᶠ[𝓝 t] fun u => moment ν 4 u + b) :
    μ = ν ∧ b = 0 := by
  have hm : μ = ν := by
    apply MeasureTheory.ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro f
    let g : C(Span M,ℝ) := ⟨fun s => (t - (s:ℝ))^5 * f s,
      ((continuous_const.sub continuous_subtype_val).pow 5).mul f.continuous⟩
    have e := weighted_integrals μ ν ht
      (fun n => (window_moments μ ν ht eq n).eq_of_nhds) g
    have inv : (fun s : Span M => ((t - (s:ℝ))⁻¹)^5 * g s) = fun s => f s := by
      ext s
      change ((t - (s:ℝ))⁻¹)^5 * ((t - (s:ℝ))^5 * f s) = f s
      rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀
        (sub_pos.mpr (s.property.2.trans_lt ht)).ne', one_pow, one_mul]
    rw [inv] at e
    exact e
  have e : moment μ 4 t = moment ν 4 t + b := eq.eq_of_nhds
  rw [hm] at e
  exact ⟨hm, by linarith⟩

/-- Removing h from the canonical momentum gives the first-order system. -/
theorem canonical_momentum {v h : ℝ → ℂ} {k : ℂ} {u : ℝ}
    (dv : HasDerivAt v (deriv v u) u)
    (dh : HasDerivAt h (deriv h u) u)
    (ode : HasDerivAt (deriv v) ((deriv h u + h u ^ 2 - k^2) * v u) u) :
    HasDerivAt (fun x => deriv v x - h x * v x)
      (-k^2 * v u - h u * (deriv v u - h u * v u)) u := by
  convert ode.sub (dh.mul dv) using 1
  ring

open scoped ComplexConjugate

/-- The complex interference coefficient alone fixes both occupations
and the right reflection amplitude for a normalised incoming mode. -/
theorem reflection_of_interference {a b c d : ℂ}
    (left : Complex.normSq a - Complex.normSq b = 1)
    (right : Complex.normSq c - Complex.normSq d = 1)
    (same : a * conj b = c * conj d) :
    Complex.normSq b = Complex.normSq d ∧ b / a = d / c := by
  have he := congrArg Complex.normSq same
  simp only [map_mul, Complex.normSq_conj] at he
  have ne := Complex.normSq_nonneg b
  have nf := Complex.normSq_nonneg d
  have h : (Complex.normSq b - Complex.normSq d) *
      (1 + Complex.normSq b + Complex.normSq d) = 0 := by
    nlinarith [congrArg (fun x => x * Complex.normSq b) left,
      congrArg (fun x => x * Complex.normSq d) right]
  have e := (mul_eq_zero.mp h).resolve_right (by linarith)
  have f : Complex.normSq a = Complex.normSq c := by linarith
  refine ⟨sub_eq_zero.mp e, ?_⟩
  have g := congrArg (starRingEnd ℂ) same
  simp only [map_mul, starRingEnd_apply, star_star] at g
  rw [div_eq_mul_inv, div_eq_mul_inv, Complex.inv_def, Complex.inv_def, f]
  rw [← mul_assoc, ← mul_assoc, mul_comm b, mul_comm d]
  change conj a * b = conj c * d at g
  rw [g]


end
end ClockPressure

#print axioms ClockPressure.continuous_kernel
#print axioms ClockPressure.moment_deriv
#print axioms ClockPressure.lift_window
#print axioms ClockPressure.window_moments
#print axioms ClockPressure.map_int
#print axioms ClockPressure.map_cont
#print axioms ClockPressure.weighted_integrals
#print axioms ClockPressure.window_unique
#print axioms ClockPressure.canonical_momentum
#print axioms ClockPressure.reflection_of_interference
