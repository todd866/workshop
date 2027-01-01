import Mathlib

/-! The response of a small radial null loop to two incident scalar profiles.
Analytic field and characteristic hypotheses are set out in CLOCK_CONTACT.md. -/
namespace ClockContact
noncomputable section
open Real MeasureTheory Filter Topology

/-- Trace-reversed spherical Einstein equations, with W = Λ + κV.
Use area variable R = r² and B = 2 log Ω + log r. -/
theorem geometric_source {r ru rv ruv ω W κ dot Luv : ℝ} (hr : 0 < r)
    (hθ : r*ruv = -ru*rv - ω^2/4 + W*ω^2*r^2/4)
    (hmix : Luv*r^2 = ru*rv + ω^2/4 - κ/2*r^2*dot) :
    2*r*ruv + 2*ru*rv = ω^2/2*(W*r^2-1) ∧
    2*Luv + ruv/r - ru*rv/r^2 = ω^2/(4*r^2)+W*ω^2/4-κ*dot := by
  constructor
  · linarith
  · field_simp
    linarith

def loop (a b c d : ℝ) := 2*(d-c-b+a)

theorem gauge_independent (a b c d p q s t : ℝ) :
    loop (a+p+s) (b+q+s) (c+p+t) (d+q+t) = loop a b c d := by
  unfold loop
  ring

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem point_error {X Y e f : H} {p q a b : ℝ}
    (he : ‖e‖ = 1) (hf : ‖f‖ = 1) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (ha : ‖X - p • e‖ ≤ a) (hb : ‖Y - q • f‖ ≤ b) :
    |inner ℝ X Y - inner ℝ e f * (p*q)| ≤ (p+a)*(q+b) - p*q := by
  have hx : ‖X‖ ≤ p+a := by
    have h := norm_add_le (p • e) (X-p • e)
    rw [add_sub_cancel, norm_smul, he, mul_one, Real.norm_of_nonneg hp] at h
    linarith
  have h1 := (abs_real_inner_le_norm X (Y-q • f)).trans
    (mul_le_mul hx hb (norm_nonneg _) ((norm_nonneg _).trans hx))
  have h2 := (abs_real_inner_le_norm (X-p • e) (q • f)).trans
    (mul_le_mul_of_nonneg_right ha (norm_nonneg _))
  rw [norm_smul, hf, mul_one, Real.norm_of_nonneg hq] at h2
  have h := (abs_add_le _ _).trans (add_le_add h1 h2)
  rw [inner_sub_right, inner_sub_left, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right] at h
  convert h using 2 <;> ring

/-- The pointwise estimate integrates with separate row and column
envelopes. No lower bound on either incident derivative is required. -/
theorem integral_error {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    {p a : α → ℝ} {q b : β → ℝ} {Z : α × β → ℝ} {ρ h E : ℝ}
    (hp : Integrable p μ) (hq : Integrable q ν) (ha : Integrable a μ)
    (hb : Integrable b ν) (hz : Integrable Z (μ.prod ν))
    (h1 : (∫ x, p x ∂μ) = h) (h2 : (∫ y, q y ∂ν) = h)
    (h3 : (∫ x, a x ∂μ) = E) (h4 : (∫ y, b y ∂ν) = E)
    (herr : ∀ z, |Z z - ρ*(p z.1*q z.2)| ≤
      (p z.1+a z.1)*(q z.2+b z.2)-p z.1*q z.2) :
    |(∫ z, Z z ∂μ.prod ν) - ρ*h^2| ≤ E*(2*h+E) := by
  have hm := hp.mul_prod hq
  have ht := (hp.add ha).mul_prod (hq.add hb)
  have hbound := (abs_integral_le_integral_abs).trans
    (integral_mono (hz.sub (hm.const_mul ρ)).abs (ht.sub hm) herr)
  simp only [Pi.sub_apply] at hbound
  rw [integral_sub hz (hm.const_mul ρ), integral_const_mul, integral_prod_mul, h1, h2,
    integral_sub ht hm, integral_prod_mul, integral_prod_mul] at hbound
  simp only [Pi.add_apply] at hbound
  rw [integral_add hp ha,
    integral_add hq hb, h1, h2, h3, h4] at hbound
  rw [show (h+E)*(h+E)-h*h = E*(2*h+E) by ring] at hbound
  simpa [sq] using hbound

/-- Bound the integrated transport error using only a small geometric
coefficient, independent of pulse shape. -/
theorem transport {E h l : ℝ} (hl : l < 1) (he : E ≤ l*(2*h+E)) :
    E ≤ 2*l*h/(1-l) := by
  rw [le_div_iff₀ (by linarith : 0 < 1-l)]
  linarith

def err (l : ℝ) := 4*l/(1-l)^2

theorem product_error {E h l : ℝ} (h0 : 0 ≤ h) (he : 0 ≤ E)
    (hl : l < 1) (hb : E ≤ l*(2*h+E)) :
    E*(2*h+E) ≤ err l*h^2 := by
  have h1 := transport hl hb
  have hp : 0 < 1-l := by linarith
  refine (mul_le_mul h1 (add_le_add le_rfl h1) (by positivity) (he.trans h1)).trans_eq ?_
  unfold err
  field_simp
  ring

theorem cross_energy {E h l ρ S : ℝ} (hh : 0 ≤ h) (he : 0 ≤ E)
    (hl : l ≤ 1/4) (hb : E ≤ l*(2*h+E))
    (hc : |ρ| ≤ 1) (hs : |S-ρ*h^2| ≤ E*(2*h+E)) :
    |S-ρ*h^2| ≤ err l*h^2 ∧ |S| ≤ 4*h^2 := by
  refine ⟨hs.trans (product_error hh he (by linarith) hb), ?_⟩
  have hh1 : E ≤ h := by
    have hx := mul_le_mul_of_nonneg_right hl (show 0 ≤ 2*h+E by linarith)
    linarith
  have h1 : E*(2*h+E) ≤ 3*h^2 := by nlinarith [mul_le_mul_of_nonneg_left hh1 he, mul_le_mul_of_nonneg_left hh1 hh]
  have h2 := abs_le.mp hs
  have h3 := abs_le.mp hc
  rw [abs_le]
  constructor <;> nlinarith [mul_le_mul_of_nonneg_right h3.1 (sq_nonneg h),
    mul_le_mul_of_nonneg_right h3.2 (sq_nonneg h)]

/-- Bound the two-metric difference without freezing the geometry. D is
the sum of the two supremum differences. K is κ h² and t is area times
a common Lipschitz bound. -/
theorem metric_feedback {t D K : ℝ} (hd : 0 ≤ D) (hk : 0 ≤ K) (hl : 0 ≤ t) (ht : t ≤ 1/2)
    (hb : D ≤ t*(D+K)+8*K) :
    D ≤ 17*K ∧ t*(D+K) ≤ 18*t*K := by
  have hh := mul_le_mul_of_nonneg_right ht (add_nonneg hd hk)
  have hu : D ≤ 17*K := by linarith
  exact ⟨hu, by nlinarith [mul_le_mul_of_nonneg_left hu hl]⟩

def budget (l t c : ℝ) := 2*err l + 18*(1+c)*t

/-- eta is the oriented radial boost difference between two solutions,
not the boost after putting both sources into a common geometry. -/
theorem loop_estimate {t D K c l η ρ σ S T geom radius : ℝ}
    (hd : 0 ≤ D) (hk : 0 ≤ K) (ht0 : 0 ≤ t) (ht : t ≤ 1/2) (hc : 0 ≤ c)
    (hb : D ≤ t*(D+K)+8*K)
    (hS : |S-ρ*K| ≤ err l*K) (hT : |T-σ*K| ≤ err l*K)
    (hg : |geom| ≤ t*(D+K)) (hr : |radius| ≤ c*(t*(D+K)))
    (hη : η = geom-radius-(S-T)) :
    |η+(ρ-σ)*K| ≤ budget l t c*K := by
  obtain ⟨_,hu⟩ := metric_feedback hd hk ht0 ht hb
  have h1 := abs_le.mp (hg.trans hu)
  have h2 := abs_le.mp (hr.trans (mul_le_mul_of_nonneg_left hu hc))
  have h3 := abs_le.mp hS
  have h4 := abs_le.mp hT
  unfold budget
  rw [abs_le]
  constructor <;> linarith

theorem normalised {η ρ σ K d : ℝ} (hk : 0 < K)
    (he : |η+(ρ-σ)*K| ≤ d*K) : |(-η/K)-(ρ-σ)| ≤ d := by
  rw [show -η/K-(ρ-σ) = -(η+(ρ-σ)*K)/K by field_simp; ring, abs_div,
    abs_neg, abs_of_pos hk]
  exact (div_le_iff₀ hk).mpr he

theorem limit_response {l t η K : ℕ → ℝ} (ρ σ c : ℝ)
    (hl : Tendsto l atTop (𝓝 0)) (ht : Tendsto t atTop (𝓝 0))
    (hk : ∀ n, 0 < K n)
    (he : ∀ n, |η n+(ρ-σ)*K n| ≤ budget (l n) (t n) c*K n) :
    Tendsto (fun n => -η n / K n) atTop (𝓝 (ρ-σ)) := by
  have h0 : Tendsto (fun n => budget (l n) (t n) c) atTop (𝓝 0) := by
    have hq := ((hl.const_mul 4).div ((tendsto_const_nhds (x := (1:ℝ)) |>.sub hl).pow 2)
      (by norm_num))
    simpa [budget, err] using (hq.const_mul 2).add (ht.const_mul (18*(1+c)))
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [h0.eventually (gt_mem_nhds hε)] with n hn
  rw [Real.dist_eq]
  exact lt_of_le_of_lt (normalised (hk n) (he n)) hn

theorem resolved {η ρ σ K d : ℝ} (hk : 0 < K) (hd : d < ρ-σ)
    (he : |η+(ρ-σ)*K| ≤ d*K) : η < 0 := by
  linarith [(abs_le.mp he).2, mul_lt_mul_of_pos_right hd hk]

/-- The sign of an integral determines a nonempty region of the
corresponding sign for continuous smooth solutions. This lemma supplies the point. -/
theorem clock_point {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {S : α → ℝ} {d K : ℝ} (hK : 0 < K) (hd : d < 1)
    (he : |(∫ z, S z ∂μ) - K| ≤ d*K) : ∃ z, 0 < S z := by
  by_contra! h
  have hx := integral_nonpos h (μ := μ)
  linarith [(abs_le.mp he).1, mul_lt_mul_of_pos_right hd hK]

/-- The mass term in angular curvature polarises to the mixed matrix entry.
The error is written before division by the square of the pulse amplitude. -/
theorem angular_pair (P : H →ₗ[ℝ] H →ₗ[ℝ] ℝ) (e f : H) (h : ℝ)
    (hs : P e f = P f e) :
    P (h • (e+f)) (h • (e+f))/2 - P (h • (e-f)) (h • (e-f))/2 =
      2*h^2*P e f := by
  simp only [map_smul, map_add, map_sub, LinearMap.smul_apply, LinearMap.add_apply,
    LinearMap.sub_apply, smul_eq_mul, hs]
  ring

theorem angular_error {a b x y k h δ : ℝ} (hk : 0 < k) (hh : 0 < h)
    (ha : |a-x| ≤ δ*k*h^2) (hb : |b-y| ≤ δ*k*h^2) :
    |(a-b)/(2*k*h^2)-(x-y)/(2*k*h^2)| ≤ δ := by
  rw [← sub_div, abs_div, abs_of_pos (by positivity : 0 < 2*k*h^2),
      div_le_iff₀ (by positivity : 0 < 2*k*h^2)]
  have h1 := abs_le.mp ha
  have h2 := abs_le.mp hb
  rw [abs_le]
  constructor <;> linarith

/-- Corner coefficients of the geometric part of the second variation.
The direct potential and cosmological terms cancel after radius subtraction. -/
theorem second_geometry {r : ℝ} (hr : 0 < r) (g Λ ρ m : ℝ) :
    g/4*(m-ρ*(1/r^2+Λ)) - (g/2*(ρ*(1-Λ*r^2)+m*r^2))/(2*r^2) =
      -(g/(2*r^2))*ρ := by
  field_simp
  ring

def shape (x y : ℝ) := x*(1-y)+y*(1-x)

def correction (x y ab c area ρ m ω : ℝ) :=
  ρ*(-2*c*(1-x)*(1-y)+ab*shape x y+(ab+area)*x*y)-ω*m*shape x y/4

theorem wave_correction (x y ab c area ρ m ω : ℝ) :
    -2*c*ρ*(1-x)*(1-y)+(ab*ρ-ω*m/4)*(x*(1-y)+y*(1-x))+
      ab*ρ*x*y+area*ρ*x*y = correction x y ab c area ρ m ω := by
  unfold correction shape
  ring

theorem contact_example (M : ℝ) :
    correction (1/3) (1/4) (-1/16) (1/16) (1/8) 1 M 1 =
      -1/12-5*M/48 := by
  unfold correction shape
  ring

theorem orthogonal_reversal (x y ab c area m ω : ℝ) :
    correction x y ab c area 0 m ω - correction x y ab c area 0 (-m) ω =
      -ω*m*shape x y/2 := by
  unfold correction
  ring

theorem shape_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hu : x < 1) (hv : y < 1) : 0 < shape x y :=
  add_pos (mul_pos hx (by linarith)) (mul_pos hy (by linarith))

theorem recover_entry {x y ω m signal : ℝ} (hw : 0 < ω) (hs : 0 < shape x y)
    (he : signal = ω*m*shape x y/4) : 4*signal/(ω*shape x y) = m := by
  rw [he]
  field_simp

theorem frame_limit {a b : ℕ → ℝ} (m : ℝ) (h : Tendsto b atTop (𝓝 0))
    (he : ∀ n, |a n-m| ≤ b n) : Tendsto a atTop (𝓝 m) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [h.eventually (gt_mem_nhds hε)] with n hn
  rw [Real.dist_eq]
  exact lt_of_le_of_lt (he n) hn

end
end ClockContact
#print axioms ClockContact.geometric_source
#print axioms ClockContact.gauge_independent
#print axioms ClockContact.point_error
#print axioms ClockContact.integral_error
#print axioms ClockContact.transport
#print axioms ClockContact.product_error
#print axioms ClockContact.cross_energy
#print axioms ClockContact.metric_feedback
#print axioms ClockContact.loop_estimate
#print axioms ClockContact.normalised
#print axioms ClockContact.limit_response
#print axioms ClockContact.resolved
#print axioms ClockContact.clock_point
#print axioms ClockContact.angular_pair
#print axioms ClockContact.angular_error
#print axioms ClockContact.second_geometry
#print axioms ClockContact.wave_correction
#print axioms ClockContact.contact_example
#print axioms ClockContact.orthogonal_reversal
#print axioms ClockContact.shape_pos
#print axioms ClockContact.recover_entry
#print axioms ClockContact.frame_limit
