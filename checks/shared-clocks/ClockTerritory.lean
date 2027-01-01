import Mathlib

/-! Bounds for the spatially local clock array.
Field and geometric input assumptions are recorded in CLOCK_TERRITORY.md. -/
namespace ClockTerritory
noncomputable section
open Real Finset Filter Topology MeasureTheory

theorem separation {q a : ℝ} (hq : 1/3 ≤ q) (ha : a ≤ 1/4) (h0 : 0 ≤ a) :
    2*(1+1/32) < 3*(1-(1-q)*a) := by
  nlinarith [mul_le_mul_of_nonneg_right hq h0]

/-- In units of the earlier scale factor, the later unit ball plus its
past light cone has radius one. Add the initial source radius. -/
theorem cone {a b r : ℝ} (x : ℝ) (h : x ≤ (a-b)+b+r*a) :
    x ≤ (1+r)*a := by linarith

theorem at_most_one {X : Type*} [MetricSpace X] (a b z : X)
    {R : ℝ} (sep : 2*R < dist a b) (near : dist a z ≤ R) :
    R < dist b z := by
  have h := dist_triangle a z b
  rw [dist_comm z b] at h
  linarith

/-- A cap of chord radius D contains the centres covering its half-cap
once 3/a ≤ D/2. Their number is at least D² a²/36. -/
theorem cap_count {m D a : ℝ} (ha : 0 < a)
    (cover : π*(D/2)^2 ≤ m*(π*(3/a)^2)) : D^2*a^2/36 ≤ m := by
  field_simp at cover
  linarith

theorem cap_decay {k D a m c : ℝ} (hk : 0 < k) (ha : 0 < a)
    (hc : k/a^2 ≤ c) (hm : D^2*a^2/36 ≤ m) :
    k*D^2/72 ≤ m*(c/2) := by
  have hn : 0 ≤ m := le_trans (by positivity) hm
  calc
    _ = D^2*a^2/36 * ((k/a^2)/2) := by field_simp; ring
    _ ≤ _ := mul_le_mul hm (by linarith) (by positivity) hn

/-- Many small caps inside each open patch have fixed total area. -/
theorem covered_fraction {m D a q : ℝ} (ha : 0 < a)
    (hm : D^2*a^2/36 ≤ m) :
    π*D^2*q^2/144 ≤ m*(π*(q/(2*a))^2) := by
  calc
    _ = D^2*a^2/36 * (π*(q/(2*a))^2) := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hm (by positivity)

/-- Unconditional shifts from independent probe momenta. Each momentum
has variance 1/2 and each field shift has coefficient sqrt(2s) times
a real field commutator c. -/
theorem prior_noise {n : ℕ} (s c : Fin n → ℝ) {V B : ℝ}
    (hs : ∀ i, 0 ≤ s i) (hc : ∀ i, c i ^ 2 ≤ 4*V^2)
    (hB : ∑ i, s i ≤ B) :
    ∑ i, (√(2*s i)*c i)^2/2 ≤ 4*V^2*B := by
  calc
    _ ≤ ∑ i, 4*V^2*s i := by
      apply sum_le_sum
      intro i _
      rw [mul_pow, sq_sqrt (by linarith [hs i] : 0 ≤ 2*s i)]
      linarith [mul_le_mul_of_nonneg_right (hc i) (hs i)]
    _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left hB (by positivity)

def loss (b : ℝ) := b*(1+4*b)

/-- Sum of single-site hit probabilities for one direction. The
budget B counts couplings in each relevant past cone or on that ray. -/
theorem ray {n : ℕ} (hit s : Fin n → ℝ) {B V : ℝ}
    (hp : ∀ i, hit i ≤ s i*(V+4*V^2*B))
    (hv : 0 ≤ V) (hb : 0 ≤ B) (hs : ∑ i, s i ≤ B) :
    ∑ i, hit i ≤ loss (V*B) := by
  calc
    _ ≤ ∑ i, s i*(V+4*V^2*B) := sum_le_sum (fun i _ => hp i)
    _ ≤ B*(V+4*V^2*B) := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right hs (by positivity)
    _ = _ := by unfold loss; ring

theorem conformal_average (r : ℝ) :
    (∫ x in (0:ℝ)..2*r, (16*r^3-12*r^2*x+x^3)) = 12*r^4 := by
  let F := fun x : ℝ => 16*r^3*x-6*r^2*x^2+(1/4)*x^4
  have hf (x : ℝ) : HasDerivAt F (16*r^3-12*r^2*x+x^3) x := by
    have h := hasDerivAt_id' x
    convert (((h.const_mul (16*r^3)).sub
      ((h.pow 2).const_mul (6*r^2))).add ((h.pow 4).const_mul (1/4))) using 1
    push_cast
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hf x)
    ((by fun_prop : Continuous (fun x => 16*r^3-12*r^2*x+x^3)).intervalIntegrable _ _)]
  unfold F
  ring

theorem loss_control {z : ℝ} (hn : 0 ≤ z) (hz : z ≤ 59*(11/10000)*(1/32)^3) :
    loss z < 2/1000000 := by
  unfold loss
  nlinarith

theorem calibration :
    9/(16*π^2*(1/32)^2) ≤ 59 ∧
    (1/20)*exp (-4)/(1-exp (-2)) ≤ 11/10000 := by
  constructor
  · rw [div_le_iff₀ (by positivity)]
    nlinarith [Real.pi_gt_d2]
  · have he : (2.71:ℝ) ≤ exp 1 := by linarith [Real.exp_one_gt_d9]
    have h2 : 73/10 ≤ exp 2 := by
      rw [show (2:ℝ) = 1+1 by norm_num, exp_add]
      nlinarith
    rw [div_le_iff₀ (sub_pos.mpr (exp_lt_one_iff.mpr (by norm_num : (-2:ℝ)<0)))]
    rw [exp_neg, exp_neg, show (4:ℝ) = 2+2 by norm_num, exp_add]
    have h0 := exp_pos 2
    field_simp
    nlinarith

theorem fraction {p L : ℝ} (hm : p*(1/1000) ≤ L) (hl : L < 2/1000000) :
    998/1000 < 1-p := by linarith

/-- A momentum shift sqrt(2*g*r³) times a vacuum quadrature times
a normalised ball profile. The field Hamiltonian has a factor 1/2. -/
theorem kick {r g : ℝ} (hr : 0 < r) (hg : 0 ≤ g) :
    (1/2)*(√(2*g*r^3))^2*(1/2)/(4*π*r^3/3) = 3*g/(8*π) := by
  rw [sq_sqrt (by positivity)]
  field_simp
  ring

/-- w''=-B w in conformal time. B is frequency squared. -/
theorem mode_deriv {w v B : ℝ → ℝ} {t D : ℝ} (hb : 0 < B t)
    (hw : HasDerivAt w (v t) t) (hv : HasDerivAt v (-B t*w t) t)
    (hd : HasDerivAt B D t) :
    HasDerivAt (fun u => w u ^ 2 + v u ^ 2 / B u)
      (-(v t)^2*D/(B t)^2) t := by
  convert (hw.pow 2).add ((hv.pow 2).div hd hb.ne') using 1
  simp only [Pi.pow_apply]
  push_cast
  field_simp
  ring

theorem decreasing_mode {w v B : ℝ → ℝ} {s t : ℝ} (hst : s < t)
    (h : ∀ u ∈ Set.Icc s t, (0 < B u) ∧ HasDerivAt w (v u) u ∧
      HasDerivAt v (-B u*w u) u ∧ ∃ D, 0 ≤ D ∧ HasDerivAt B D u) :
    w t^2 + v t^2/B t ≤ w s^2 + v s^2/B s := by
  let f := fun u => w u ^ 2 + v u ^ 2 / B u
  have hd (u) (hu : u ∈ Set.Icc s t) : ∃ d, HasDerivAt f d u ∧ d ≤ 0 := by
    obtain ⟨hp,hw,hv,D,hD,hB⟩ := h u hu
    exact ⟨_,mode_deriv hp hw hv hB,
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (sq_nonneg _)) hD) (sq_nonneg _)⟩
  obtain ⟨u,hu,he⟩ := exists_deriv_eq_slope f hst
    (fun u hu => (hd u hu).choose_spec.1.continuousAt.continuousWithinAt)
    (fun u hu => (hd u (Set.Ioo_subset_Icc_self hu)).choose_spec.1.differentiableAt.differentiableWithinAt)
  obtain ⟨d,hf,hn⟩ := hd u (Set.Ioo_subset_Icc_self hu)
  rw [hf.deriv] at he
  rw [he, div_le_iff₀ (sub_pos.mpr hst), zero_mul] at hn
  exact sub_nonpos.mp hn

/-- No loss in the Fourier split before spatial localisation. K = |k|²,
V = (M-2)a². For V=0 the second component vanishes. -/
theorem split_identity {K V : ℝ} (hk : 0 < K) (hv : 0 ≤ V) (v : ℝ) :
    (K/(K+V)*v)^2 + V*K*(v/(K+V))^2 = K*(v^2/(K+V)) := by
  field_simp

theorem mode_budget {K V W v u : ℝ} (hk : 0 < K) (hv : 0 ≤ V)
    (h : W^2+v^2/(K+V) ≤ u^2/K) :
    (K/(K+V)*v)^2 + V*K*(v/(K+V))^2 + K*W^2 ≤ u^2 := by
  rw [split_identity hk hv]
  have ht := mul_le_mul_of_nonneg_left h hk.le
  rw [mul_div_cancel₀ _ hk.ne'] at ht
  linarith

/-- b, c and d are norms of the three Fourier pieces. l and m are
the square root of half the rescaled potential and of one half. -/
theorem square_sum (b c d l m : ℝ) :
    (b+l*c+m*d)^2 ≤ (1+l^2+m^2)*(b^2+c^2+d^2) := by
  nlinarith only [sq_nonneg (c-l*b), sq_nonneg (d-m*b), sq_nonneg (m*c-l*d)]

theorem local_energy {b c d l m M F E : ℝ}
    (hl : l^2 = (M-2)/2) (hm : m^2 = 1/2)
    (hbudget : b^2+c^2+d^2 ≤ F)
    (hE : E ≤ (b+l*c+m*d)^2+(1+M/2)*d^2) :
    E ≤ (M+3/2)*F := by
  have hM : 2 ≤ M := by nlinarith
  have hh := square_sum b c d l m
  rw [hl,hm] at hh
  have hd : d^2 ≤ F := by nlinarith
  nlinarith only [hE, hh, mul_le_mul_of_nonneg_left hbudget
    (by linarith : 0 ≤ 1+(M-2)/2+1/2),
    mul_le_mul_of_nonneg_left hd (by linarith : 0 ≤ 1+M/2)]

theorem pulse_decay {u j p : ℝ} (hj : 0 ≤ j) (hu : j ≤ u) :
    exp (j-u) * exp (-p*j) ≤ exp (-(min p 1)*u) := by
  rw [← exp_add, exp_le_exp]
  rcases le_total p 1 with h|h
  · rw [min_eq_left h]
    nlinarith
  · rw [min_eq_right h]
    nlinarith

theorem decay_sum {n : ℕ} {u p : ℝ} (time : Fin n → ℝ)
    (h0 : ∀ i, 0 ≤ time i) (h1 : ∀ i, time i ≤ u) :
    ∑ i, exp (time i-u)*exp (-p*time i) ≤ n*exp (-(min p 1)*u) := by
  simpa using sum_le_sum (s := univ) (fun i _ => pulse_decay (p := p) (h0 i) (h1 i))


/-- q is a conditional variance at a monitored probe. Bounding it by its
unconditional moment h gives a lower bound on the vacuum probability. -/
theorem gaussian_factor {q h : ℝ} (hq : 0 ≤ q) (hh : q ≤ h) :
    exp (-h) ≤ 1 / √(1+2*q) := by
  rw [exp_neg, ← one_div]
  apply one_div_le_one_div_of_le (by positivity)
  rw [Real.sqrt_le_iff]
  refine ⟨(exp_pos _).le, ?_⟩
  rw [sq, ← exp_add]
  linarith [add_one_le_exp (h+h)]

theorem gaussian_ray {n : ℕ} (q h : Fin n → ℝ) {L : ℝ}
    (hq : ∀ i, 0 ≤ q i) (hh : ∀ i, q i ≤ h i) (hL : ∑ i, h i ≤ L) :
    exp (-L) ≤ ∏ i, 1 / √(1+2*q i) := by
  calc
    _ ≤ exp (∑ i, -h i) := by rw [sum_neg_distrib, exp_le_exp]; linarith
    _ ≤ _ := by
      rw [Real.exp_sum]
      suffices hs : ∀ s : Finset (Fin n), ∏ i ∈ s, exp (-h i) ≤
          ∏ i ∈ s, 1 / √(1+2*q i) from hs univ
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [prod_insert ha, prod_insert ha]
        exact mul_le_mul (gaussian_factor (hq a) (hh a)) ih
          (prod_nonneg (fun _ _ => (exp_pos _).le)) (by positivity)
end
end ClockTerritory
#print axioms ClockTerritory.separation
#print axioms ClockTerritory.cone
#print axioms ClockTerritory.at_most_one
#print axioms ClockTerritory.cap_count
#print axioms ClockTerritory.cap_decay
#print axioms ClockTerritory.covered_fraction
#print axioms ClockTerritory.prior_noise
#print axioms ClockTerritory.ray
#print axioms ClockTerritory.conformal_average
#print axioms ClockTerritory.loss_control
#print axioms ClockTerritory.calibration
#print axioms ClockTerritory.fraction
#print axioms ClockTerritory.kick
#print axioms ClockTerritory.mode_deriv
#print axioms ClockTerritory.decreasing_mode
#print axioms ClockTerritory.split_identity
#print axioms ClockTerritory.mode_budget
#print axioms ClockTerritory.square_sum
#print axioms ClockTerritory.local_energy
#print axioms ClockTerritory.pulse_decay
#print axioms ClockTerritory.decay_sum
#print axioms ClockTerritory.gaussian_factor
#print axioms ClockTerritory.gaussian_ray
