import Mathlib

/-! A product-controlled clock probe. The analytic reductions and field
assumptions are in CLOCK_PRODUCT.md. -/
namespace ClockProduct
noncomputable section
open Real MeasureTheory Filter Topology Finset

/-- Cauchy on a compact interval, using the squared deviation from the mean. -/
theorem slice_mass {a : ℝ} (ha : 0 < a) (f : ℝ → ℝ)
    (hf : IntegrableOn f (Set.Icc (-a) a))
    (h2 : IntegrableOn (fun x => f x ^ 2) (Set.Icc (-a) a)) :
    (∫ x in Set.Icc (-a) a, f x)^2 ≤ 2*a*∫ x in Set.Icc (-a) a, f x ^ 2 := by
  let s := Set.Icc (-a) a
  let L := ∫ x in s, f x
  have h1 : IntegrableOn (fun _ : ℝ => L^2) s :=
    integrableOn_const (by simp [s])
  have h : 0 ≤ ∫ x in s, ((2*a)^2*f x^2 - 4*a*L*f x + L^2) :=
    integral_nonneg (fun x => by dsimp; nlinarith only [sq_nonneg (2*a*f x-L)])
  have hn : IntegrableOn (fun x => (2*a)^2*f x^2-4*a*L*f x) s :=
    (h2.const_mul _).sub (hf.const_mul _)
  rw [integral_add hn h1] at h
  dsimp only [s] at h
  rw [integral_sub (h2.const_mul _) (hf.const_mul _),
    integral_const_mul, integral_const_mul, setIntegral_const] at h
  dsimp only [L,s] at h
  rw [Real.volume_real_Icc, max_eq_left (by linarith), smul_eq_mul] at h
  apply le_of_mul_le_mul_left _ (show 0 < 2*a by positivity)
  linarith only [h]

/-- Unnormalised Fourier integral cut down to one interval. The general
unit phase kernel covers forward and inverse transforms. -/
def slice (a : ℝ) (K : ℝ → ℝ → ℂ) (f : ℝ → ℂ) (t : ℝ) :=
  ∫ x in Set.Icc (-a) a, K t x * f x

theorem slice_estimate {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a*b = π/9)
    (K : ℝ → ℝ → ℂ) (hk : ∀ t x, ‖K t x‖ = 1) (f : ℝ → ℂ)
    (hf : IntegrableOn (fun x => ‖f x‖) (Set.Icc (-a) a))
    (h2 : IntegrableOn (fun x => ‖f x‖ ^ 2) (Set.Icc (-a) a)) :
    (∫ t in Set.Icc (-b) b, ‖slice a K f t‖^2)/(2*π) ≤
      2/9 * ∫ x in Set.Icc (-a) a, ‖f x‖^2 := by
  let M := ∫ x in Set.Icc (-a) a, ‖f x‖^2
  have hi : IntegrableOn (fun _ : ℝ => 2*a*M) (Set.Icc (-b) b) :=
    integrableOn_const (by simp)
  have ht (t : ℝ) : ‖slice a K f t‖^2 ≤ 2*a*M := by
    have h := norm_integral_le_integral_norm (μ := volume.restrict (Set.Icc (-a) a))
      (fun x => K t x * f x)
    simp only [norm_mul, hk, one_mul] at h
    exact le_trans (pow_le_pow_left₀ (norm_nonneg _) h 2) (slice_mass ha _ hf h2)
  have h := integral_mono_of_nonneg
    (f := fun t => ‖slice a K f t‖^2) (Eventually.of_forall (fun t => sq_nonneg _))
    hi (Eventually.of_forall ht)
  rw [setIntegral_const, Real.volume_real_Icc, max_eq_left (by linarith), smul_eq_mul] at h
  rw [div_le_iff₀ (by positivity)]
  unfold M at *
  linarith only [h, congrArg (fun c => c * (∫ x in Set.Icc (-a) a, ‖f x‖^2)) hab]

/-- Combining the two Fourier wedges with the two discarded tails. -/
theorem wedge {a u x N : ℝ} (ha : 0 ≤ a) (ht : a ≤ u+x)
    (hu : u^2 ≤ 2/9*N) : a^2 ≤ N/3+3*x^2 := by
  nlinarith only [pow_le_pow_left₀ ha ht 2, hu, sq_nonneg (u-2*x)]

theorem uncertainty {a b u v x y N : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hN : N = a^2+b^2) (h1 : a ≤ u+x) (h2 : b ≤ v+y)
    (hu : u^2 ≤ 2/9*N) (hv : v^2 ≤ 2/9*N) :
    N ≤ 9*(x^2+y^2) := by
  linarith only [hN, wedge ha h1 hu, wedge hb h2 hv]

def deficit (t : ℝ) := 1-exp (-t*(π/9)^2)
def ceiling (t : ℝ) := 9/(9+deficit t)

theorem deficit_pos {t : ℝ} (ht : 0 < t) : 0 < deficit t := by
  unfold deficit
  rw [sub_pos, exp_lt_one_iff]
  exact mul_neg_of_neg_of_pos (by linarith) (by positivity)

theorem silent_bound {t x y N P : ℝ} (ht : 0 < t)
    (hN : N ≤ 9*(x^2+y^2)) (hp : P ≤ N)
    (h1 : deficit t*x^2 ≤ 1-N) (h2 : deficit t*y^2 ≤ N-P) :
    P ≤ ceiling t := by
  have hd := deficit_pos ht
  unfold ceiling
  rw [le_div_iff₀ (by positivity)]
  linarith only [h1, h2, mul_le_mul_of_nonneg_left (hp.trans hN) hd.le]

theorem repeated_silence {t : ℝ} (ht : 0 < t) :
    Tendsto (fun n : ℕ => ceiling t ^ n) atTop (𝓝 0) := by
  have h := deficit_pos ht
  apply tendsto_pow_atTop_nhds_zero_of_lt_one
  · unfold ceiling
    positivity
  · unfold ceiling
    rw [div_lt_one (by positivity)]
    linarith

/-- The sign of the homogeneous commutator agrees with the forward
null response of the mass-two controller. -/
theorem product_scale {s r e c d l : ℝ} (hs : 0 ≤ s) (hr : s ≤ r)
    (hc : 1/2 ≤ c) (hd : 1/2 ≤ d) (hl : 0 ≤ l) :
    l*e^2/4 ≤ l*c*(r*s*(r-s)+e^2*d) := by
  have h := mul_nonneg (mul_nonneg (hs.trans hr) hs) (sub_nonneg.mpr hr)
  have h1 : e^2/2 ≤ r*s*(r-s)+e^2*d := by
    linarith [mul_le_mul_of_nonneg_left hd (sq_nonneg e)]
  have h2 := mul_le_mul hc h1 (by positivity) (by linarith)
  linarith only [mul_le_mul_of_nonneg_left h2 hl]

theorem deficit_linear {b z t : ℝ} (hb : 0 < b) (hz : 0 ≤ z) (hz1 : z ≤ 1)
    (ht : b*z ≤ t) : b*(π/9)^2/(1+b*(π/9)^2)*z ≤ deficit t := by
  let a := b*(π/9)^2
  have ha : 0 < a := by unfold a; positivity
  have h : a*z ≤ t*(π/9)^2 := by
    unfold a
    linarith only [mul_le_mul_of_nonneg_right ht (sq_nonneg (π/9))]
  have hh : exp (-(t*(π/9)^2)) ≤ 1/(1+a*z) := by
    rw [exp_neg, ← one_div]
    apply one_div_le_one_div_of_le (by positivity)
    linarith [Real.add_one_le_exp (t*(π/9)^2)]
  have hu : a/(1+a)*z ≤ 1-1/(1+a*z) := by
    field_simp
    nlinarith only [mul_nonneg (sq_nonneg a) (mul_nonneg hz (sub_nonneg.mpr hz1))]
  unfold deficit
  rw [neg_mul]
  exact hu.trans (by linarith)

theorem probability_factor {t d : ℝ} (hd : 0 ≤ d) (ht : d ≤ deficit t) :
    ceiling t ≤ exp (-d/10) := by
  have hu : deficit t ≤ 1 := by unfold deficit; linarith [exp_pos (-t*(π/9)^2)]
  have h0 := hd.trans ht
  unfold ceiling
  calc
    _ ≤ 1-d/10 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith only [ht, mul_nonneg hd (sub_nonneg.mpr hu)]
    _ ≤ _ := by linarith only [Real.add_one_le_exp (-d/10)]

theorem weighted_survival {n : ℕ} (z t : Fin n → ℝ) {b : ℝ} (hb : 0 < b)
    (hz : ∀ i, 0 ≤ z i) (hu : ∀ i, z i ≤ 1) (ht : ∀ i, b*z i ≤ t i) :
    ∏ i, ceiling (t i) ≤ exp (-(b*(π/9)^2/(1+b*(π/9)^2))/10 * ∑ i, z i) := by
  let C := b*(π/9)^2/(1+b*(π/9)^2)
  have hc : 0 < C := by unfold C; positivity
  rw [mul_sum, Real.exp_sum]
  suffices hs : ∀ s : Finset (Fin n), ∏ i ∈ s, ceiling (t i) ≤
      ∏ i ∈ s, exp (-C/10 * z i) from hs univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have h : C*z i ≤ deficit (t i) := deficit_linear hb (hz i) (hu i) (ht i)
    have hpos := mul_nonneg hc.le (hz i)
    rw [prod_insert hi, prod_insert hi]
    refine mul_le_mul ?_ ih ?_ ?_
    · rw [show -C/10*z i = -(C*z i)/10 by ring]
      exact probability_factor hpos h
    · apply prod_nonneg
      intro k _
      have hp := (mul_nonneg hc.le (hz k)).trans (deficit_linear hb (hz k) (hu k) (ht k))
      unfold ceiling
      positivity
    · positivity

/-- If every sufficiently late event occupies at least a fixed fraction
of a cap, an exceptional set with uniformly bounded accumulated weight
cannot have arbitrarily high density there. All areas here are relative. -/
theorem density_obstruction {W covered outside bound f : ℝ}
    (hw : 0 < W)
    (hlo : f*W ≤ covered) (hhi : covered ≤ bound+outside*W)
    (ho : outside ≤ f/2) (hb : 2*bound < f*W) : False := by
  linarith [mul_le_mul_of_nonneg_right ho hw.le]

/-- Square root of the raw fourth moment after a centred Gaussian kick.
X and Y commute and the fresh noise is independent with variance one. -/
theorem fourth_kick {x y m a w : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hm : m ≤ x*y) (hw : w = x^2+6*a^2*m+3*a^4*y^2) :
    √w ≤ x+3*a^2*y := by
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  nlinarith only [hw, mul_le_mul_of_nonneg_left hm (sq_nonneg a), sq_nonneg (a^2*y)]

/-- d = E/59+e², where E is the square of the inverse scale factor.
The first term allows a common oscillator across an entire layer. -/
def weight (E e : ℝ) := E/59+e^2

theorem controller_layer {m E D e f : ℝ} (hE : 0 ≤ E) (hD : 0 ≤ D)
    (hm : m*D ≤ 16/9) :
    2*m*E*D^2 + 8*59^2*e^2*f^2 ≤ 8*59^2*weight E e*weight D f := by
  unfold weight
  nlinarith only [mul_le_mul_of_nonneg_right hm (mul_nonneg hE hD),
    mul_nonneg hE hD, mul_nonneg hE (sq_nonneg f), mul_nonneg hD (sq_nonneg e)]

theorem initial_controller {E e : ℝ} (hE : 0 ≤ E) (hu : E ≤ 1) :
    √3*(E*(1+E)/2+59*e^2) ≤ 103*weight E e := by
  have h : √3 ≤ 103/59 := by rw [Real.sqrt_le_iff]; norm_num
  unfold weight
  nlinarith only [mul_le_mul_of_nonneg_right h
    (by positivity : 0 ≤ E*(1+E)/2+59*e^2), mul_nonneg hE (sub_nonneg.mpr hu)]

/-- Comparing local and shared moments one whole layer at a time. -/
def envelope (C : ℝ) (h : ℕ → ℝ) (n : ℕ) : ℝ :=
  103*∏ j ∈ range n, (1+C*h j)

theorem envelope_sum (C : ℝ) (h : ℕ → ℝ) (n : ℕ) :
    envelope C h n = 103 + ∑ j ∈ range n, C*h j*envelope C h j := by
  induction n with
  | zero => simp [envelope]
  | succ n ih =>
    rw [sum_range_succ, ← add_assoc, ← ih]
    unfold envelope
    rw [prod_range_succ]
    ring

theorem envelope_control {C : ℝ} {h x : ℕ → ℝ} (hc : 0 ≤ C) (hh : ∀ i, 0 ≤ h i)
    (hm : ∀ i, x i ≤ 103 + ∑ j ∈ range i, C*h j*x j) (n : ℕ) :
    x n ≤ envelope C h n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [envelope_sum]
    refine (hm n).trans (add_le_add_right (sum_le_sum ?_) _)
    intro j hj
    exact mul_le_mul_of_nonneg_left (ih j (mem_range.mp hj)) (mul_nonneg hc (hh j))

theorem envelope_exp {C : ℝ} {h : ℕ → ℝ} (hc : 0 ≤ C) (hh : ∀ i, 0 ≤ h i)
    (n : ℕ) : envelope C h n ≤ 103 * exp (C * ∑ j ∈ range n, h j) := by
  induction n with
  | zero => simp [envelope]
  | succ n ih =>
    rw [sum_range_succ, mul_add, exp_add, ← mul_assoc]
    have hstep : envelope C h (n+1) = envelope C h n * (1+C*h n) := by
      unfold envelope
      rw [prod_range_succ, mul_assoc]
    rw [hstep]
    exact mul_le_mul ih (by linarith only [add_one_le_exp (C*h n)])
      (add_nonneg zero_le_one (mul_nonneg hc (hh n))) (by positivity)

theorem small_budget {C H : ℝ} (hc : 0 ≤ C) (hu : C ≤ 13/100)
    (hh : H ≤ 1/1250) : 103*exp (C*H) ≤ 104 := by
  have he := Real.add_one_le_exp (-(C*H))
  rw [exp_neg] at he
  have h0 := exp_pos (C*H)
  rw [← one_div, le_div_iff₀ h0] at he
  have hx : C*H ≤ 1/104 := by nlinarith
  nlinarith only [he, mul_le_mul_of_nonneg_left hx h0.le]

theorem loss_calibration {H : ℝ} (hh : H ≤ 1/1250) :
    (1/655360)*104^2*H < 14/1000000 := by linarith

/-- Positive probability in at least one input state survives pulling an
effect back through a dense-range silent Kraus operator. -/
theorem dense_prefix {X : Type*} [TopologicalSpace X] {K : X → X}
    (hk : DenseRange K) {f g : X → ℝ} (hc : Continuous f)
    (hg : ∀ x, f (K x) ≤ g x) (hf : ∃ x, 0 < f x) : ∃ x, 0 < g x := by
  by_contra! h
  obtain ⟨x,hx⟩ := hf
  have hs : Set.range K ⊆ {y | f y ≤ 0} := by
    rintro _ ⟨y,rfl⟩
    exact (hg y).trans (h y)
  exact hx.not_ge (closure_minimal hs (isClosed_le hc continuous_const) (hk x))

/-- Summing only those sites dangerous to a single ray. -/
theorem ray_loss {n : ℕ} (p z : Fin n → ℝ) {H W l : ℝ}
    (hl : 0 ≤ l) (hb : ∑ i, z i ≤ H)
    (hp : ∀ i, p i ≤ l*W^2*z i) : ∑ i, p i ≤ l*W^2*H := by
  calc
    _ ≤ ∑ i, l*W^2*z i := sum_le_sum (fun i _ => hp i)
    _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left hb (by positivity)

theorem shared_budget :
    exp (-4)/(1-exp (-2))/59 ≤ 3/8000 := by
  have h2 : 73/10 ≤ exp 2 := by
    rw [show (2:ℝ) = 1+1 by norm_num, exp_add]
    nlinarith [Real.exp_one_gt_d9]
  rw [div_le_iff₀ (by norm_num), div_le_iff₀
    (sub_pos.mpr (exp_lt_one_iff.mpr (by norm_num : (-2:ℝ)<0)))]
  rw [exp_neg, exp_neg, show (4:ℝ) = 2+2 by norm_num, exp_add]
  have h0 := exp_pos 2
  field_simp
  nlinarith

theorem inverse_square_series (n : ℕ) :
    ∑ i ∈ range n, 1/((i:ℝ)+1)^2 ≤ 2-2/((n:ℝ)+1) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [sum_range_succ]
    push_cast
    have h : 1/((n:ℝ)+1)^2 ≤ 2/((n:ℝ)+1)-2/((n:ℝ)+1+1) := by
      field_simp
      linarith
    linarith

/-- An unconditional gate adds a nonnegative second moment, since the
incoming probe momentum is centred and independent. -/
theorem noise_floor {x y a : ℝ} (hy : 0 ≤ y) : x ≤ x+a^2*y := by
  exact le_add_of_nonneg_right (by positivity)

theorem work_per_site {r ell m : ℝ} (hr : 0 < r) (hl : 0 ≤ ell) :
    (1/2)*(√(2*ell))^2*m*(1/2)/(4*π*r^3/3) = 3*ell/(8*π*r^3)*m := by
  rw [sq_sqrt (by positivity)]
  field_simp
  ring

theorem cost_bounds {n : ℕ} (m e h : Fin n → ℝ) {V W k : ℝ}
    (hk : 0 ≤ k) (hlo : ∀ j, V*e j^2 ≤ m j) (hhi : ∀ j, m j ≤ W*h j) :
    k*V*∑ j, e j^2 ≤ ∑ j, k*m j ∧ ∑ j, k*m j ≤ k*W*∑ j, h j := by
  constructor
  · rw [mul_sum]
    exact sum_le_sum fun i _ => by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hlo i) hk
  · rw [mul_sum]
    exact sum_le_sum fun i _ => by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hhi i) hk

theorem realised_dilution {W E m : ℝ} (hE : 0 ≤ E)
    (hlo : E*(1+E)/2 ≤ m) (hhi : m ≤ W*weight E 0) :
    E/2 ≤ m ∧ m ≤ W/59*E := by
  unfold weight at hhi
  constructor <;> nlinarith

theorem inverse_budget {H S : ℝ} (hh : H ≤ 3/8000) (hs : S ≤ 2) :
    H+2*(1/100)^2*S ≤ 1/1250 := by linarith

/-- A loss of at least .001 has probability at most .014 when the
expected loss is below .000014. -/
theorem retained_area {p L : ℝ} (hm : p*(1/1000) ≤ L) (hl : L < 14/1000000) :
    986/1000 < 1-p := by linarith

end
end ClockProduct
#print axioms ClockProduct.slice_mass
#print axioms ClockProduct.slice_estimate
#print axioms ClockProduct.wedge
#print axioms ClockProduct.uncertainty
#print axioms ClockProduct.deficit_pos
#print axioms ClockProduct.silent_bound
#print axioms ClockProduct.repeated_silence
#print axioms ClockProduct.product_scale
#print axioms ClockProduct.deficit_linear
#print axioms ClockProduct.probability_factor
#print axioms ClockProduct.weighted_survival
#print axioms ClockProduct.density_obstruction
#print axioms ClockProduct.fourth_kick
#print axioms ClockProduct.controller_layer
#print axioms ClockProduct.initial_controller
#print axioms ClockProduct.envelope_sum
#print axioms ClockProduct.envelope_control
#print axioms ClockProduct.envelope_exp
#print axioms ClockProduct.small_budget
#print axioms ClockProduct.loss_calibration
#print axioms ClockProduct.dense_prefix
#print axioms ClockProduct.ray_loss
#print axioms ClockProduct.shared_budget
#print axioms ClockProduct.inverse_square_series
#print axioms ClockProduct.noise_floor
#print axioms ClockProduct.work_per_site
#print axioms ClockProduct.cost_bounds
#print axioms ClockProduct.realised_dilution
#print axioms ClockProduct.inverse_budget
#print axioms ClockProduct.retained_area
