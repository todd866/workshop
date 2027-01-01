import Mathlib

/- The product law separates one independent contact from the sum of all
   others. Population and gate hypotheses are identified in CLOCK_RAY_SPARK.md. -/
namespace RaySpark
open MeasureTheory Filter Topology Finset
noncomputable section

def port (x y : ℝ) := ((1+x)/2)^2 * ((1+y)/2)

theorem fourTurns (x y c s : ℝ) (h : x^2+y^2=1) :
    (port x (c*x+s*y) + port (-y) (-c*y+s*x) +
      port (-x) (-c*x-s*y) + port y (c*y-s*x))/4 = 3/16 + c/8 := by
  unfold port
  linear_combination (1/16+c/8)*h

theorem noCancellation (μ ν : Measure ℂ) [NullSingletonClass ν] :
    μ.prod ν {p : ℂ × ℂ | p.1 + p.2 = 0} = 0 := by
  apply Measure.measure_prod_null_of_ae_null
  · exact measurableSet_eq_fun (measurable_fst.add measurable_snd) measurable_const
  · filter_upwards with x
    have eq : Prod.mk x ⁻¹' {p : ℂ × ℂ | p.1 + p.2 = 0} = {-x} := by
      ext y
      change x+y = 0 ↔ y = -x
      constructor <;> intro h <;> linear_combination h
    simp [eq]

theorem phaseAverage {ι : Type} [Fintype ι] (z : ι → ℂ) (u : ℂ) :
    (∑ i, (u * star (z i)).re) = (u * star (∑ i, z i)).re := by
  simp [star_sum, mul_sum, Complex.re_sum]

theorem rotate {ι : Type} [Fintype ι] (z : ι → ℂ) (u : ℂ) :
    ∑ i, u*z i = u * ∑ i, z i := by rw [mul_sum]

theorem angularBound (a b t : ℝ) (h : (a-b)^2 + (1-a^2) ≤ t^2) :
    1-a^2 ≤ t^2 := by nlinarith [sq_nonneg (a-b)]

theorem firstStep (r l f a e z : ℝ) (hr : 1-1/65536 ≤ r) (hl : 1/4 ≤ l)
    (hf : 0 < f ∧ f ≤ 1/3) (ha : 1/32 ≤ a)
    (he : 0 ≤ e) (hz : 0 ≤ z) :
    e*z/86 ≤ r*l*a*e*z/(2*f) := by
  rw [le_div_iff₀ (by linarith : 0 < 2*f)]
  have k : (1-1/65536)*(1/4) ≤ r*l :=
    mul_le_mul hr hl (by norm_num) (by linarith)
  have j := mul_le_mul k ha (by norm_num) (by linarith)
  have hp : 2*f/86 ≤ r*l*a := by linarith
  nlinarith only [mul_le_mul_of_nonneg_right hp (mul_nonneg he hz)]

theorem firstHarmonic : (1/2:ℝ) ≤ (199/200)^80 := by norm_num

theorem twoSources (c a b : ℝ) (hc : 0 ≤ c ∧ c ≤ 1)
    (h : 1 ≤ 2*c^2 + 4*c) (hb : 0 ≤ b ∧ 16*b ≤ a) :
    4*b*|2*c^2-1| ≤ a*c := by
  have ht : |2*c^2-1| ≤ 4*c := by
    rw [abs_le]
    constructor <;> nlinarith
  nlinarith [mul_le_mul_of_nonneg_left ht hb.1, mul_le_mul_of_nonneg_right hb.2 hc.1]

theorem secondSlope (x y a b c : ℝ) (hx : |x| ≤ 1) (hy : |y| ≤ 1)
    (hb : 0 ≤ b) (h : 4*b*|2*c^2-1| ≤ a*c) :
    0 ≤ 2*a*c + 4*b*(2*c^2-1)*(x+y) := by
  have hv : |(2*c^2-1)*(x+y)| ≤ |2*c^2-1| * 2 := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (by linarith)) (abs_nonneg _)
  nlinarith only [h, mul_le_mul_of_nonneg_left (abs_le.mp hv).1 hb]

theorem mixedSlope (l q a m : ℝ) (hl : 1/4 ≤ l) (hq : 1/2 ≤ q)
    (ha : 1/6 ≤ a) (hm : 0 ≤ m) : m/256 ≤ l*(3/16)*q*(2*a*m) := by
  have h := mul_le_mul hl hq (by norm_num) (by linarith)
  have j := mul_le_mul h ha (by norm_num) (by linarith)
  nlinarith only [mul_le_mul_of_nonneg_right j hm, hm]

theorem advantage (l : ℝ) (hl : 1/4 ≤ l ∧ l ≤ 27/100) :
    1/3000 < l*(3/16)*(27/200)-109/20000-1/2048 ∧
    1/3000 < (1-l)*(7/8)*(17/256)-l*(5/16-3/16)-109/20000-1/2048 := by
  constructor <;> linarith

theorem premium (q a m : ℝ) (hq : 1/2 ≤ q) (ha : 1/6 ≤ a) (hm : 9/10 ≤ m) :
    27/200 ≤ q*(2*a*m^2) := by
  have h := mul_le_mul hq ha (by norm_num) (by linarith)
  have h' : (9/10)^2 ≤ m^2 := by nlinarith
  nlinarith only [mul_le_mul h h' (by norm_num) (by linarith)]

def lower (x : ℝ) := (1-1/65536)*x*(1+3*(1-x)^2/512)
def growth : ℝ := 1+1/25000

theorem below {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 9/10) :
    growth*x ≤ lower x := by
  have h : 1/100 ≤ (1-x)^2 := by nlinarith [sq_nonneg (x-9/10)]
  unfold growth lower
  nlinarith [mul_le_mul_of_nonneg_left h hx]

theorem above {x : ℝ} (hx : 9/10 ≤ x) : 9/10 ≤ lower x := by
  have h : 0 ≤ x-9/10 := by linarith
  unfold lower
  nlinarith [mul_nonneg h (sq_nonneg (1-x)),sq_nonneg (x-9/10)]

theorem finiteGrowth (m : ℕ → ℝ) (hn : ∀ i, 0 ≤ m i)
    (hs : ∀ i, lower (m i) ≤ m (i+1)) (j : ℕ) :
    min (9/10) (growth^j*m 0) ≤ m j := by
  induction j with
  | zero => simp
  | succ j ih =>
    by_cases h : 9/10 ≤ m j
    · exact (min_le_left _ _).trans ((above h).trans (hs j))
    have b := (le_of_not_ge h)
    have g : growth^j*m 0 ≤ m j := (min_le_iff.mp ih).resolve_left h
    apply (min_le_right _ _).trans
    rw [pow_succ', mul_assoc]
    exact (mul_le_mul_of_nonneg_left g (by unfold growth; norm_num)).trans
      ((below (hn j) b).trans (hs j))

theorem stays (m : ℕ → ℝ) (hn : ∀ i, 0 ≤ m i) (hs : ∀ i, lower (m i) ≤ m (i+1))
    {j : ℕ} (h : 9/10 ≤ growth^j*m 0) : ∀ k ≥ j, 9/10 ≤ m k := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => simpa [min_eq_left h] using finiteGrowth m hn hs j
  | succ i _ ih => exact (above ih).trans (hs i)

theorem onset (m : ℕ → ℝ) (hn : ∀ i, 0 ≤ m i) (hs : ∀ i, lower (m i) ≤ m (i+1))
    (hp : 0 < m 0) : ∃ j, ∀ k ≥ j, 9/10 ≤ m k := by
  obtain ⟨j,h⟩ := pow_unbounded_of_one_lt ((9/10)/m 0) (show 1 < growth by unfold growth; norm_num)
  exact ⟨j,stays m hn hs ((div_lt_iff₀ hp).mp h).le⟩

theorem upperStep (M z slope variance mean r : ℝ) (hm : 0 ≤ M) (hz : z ≤ M)
    (hs : 0 ≤ slope ∧ slope ≤ 27/800*M) (hv : variance ≤ 1)
    (hf : 1/8 ≤ mean) (hr : 0 ≤ r ∧ r ≤ 1) :
    r*(z+slope*variance/mean) ≤ 127/100*M := by
  have h : slope*variance/mean ≤ 27/100*M := by
    rw [div_le_iff₀ (by linarith : 0 < mean)]
    nlinarith
  have j : z+slope*variance/mean ≤ 127/100*M := by linarith
  exact (mul_le_mul_of_nonneg_left j hr.1).trans (by nlinarith)

theorem envelope (M : ℕ → ℝ) (e r : ℝ) (h : M 0 ≤ 27/400*e*r)
    (hs : ∀ i, M (i+1) ≤ 127/100*M i) (t : ℕ) :
    M t ≤ (127/100)^t * (27/400*e*r) := by
  induction t with
  | zero => simpa using h
  | succ t ih =>
    rw [pow_succ',mul_assoc]
    exact (hs t).trans (mul_le_mul_of_nonneg_left ih (by norm_num))

-- k indexes k+1 independent reused contacts. The probability estimates
-- linking the physical experiment to these hypotheses are written separately.
theorem byTime (P : ℕ → ℕ → ℝ) (A : ℕ → ℝ)
    (lo : ∀ k t, 1-A k*(1/growth)^t ≤ P k t) (hi : ∀ k t, P k t ≤ 1) (k : ℕ) :
    Tendsto (P k) atTop (𝓝 1) := by
  have hz : Tendsto (fun t : ℕ => (1/growth)^t) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by unfold growth; norm_num)
      (by unfold growth; norm_num)
  have ht : Tendsto (fun t : ℕ => 1-A k*(1/growth)^t) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub (hz.const_mul (A k))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le ht tendsto_const_nhds (lo k) (hi k)

theorem byContacts (P : ℕ → ℕ → ℝ) (B : ℕ → ℝ)
    (lo : ∀ k t, 0 ≤ P k t) (hi : ∀ k t, P k t ≤ B t / ((k:ℝ)+1)) (t : ℕ) :
    Tendsto (fun k => P k t) atTop (𝓝 0) := by
  have hk : Tendsto (fun k : ℕ => (k:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun k : ℕ => le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 1))
      tendsto_natCast_atTop_atTop
  have hz : Tendsto (fun k : ℕ => B t / ((k:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hk
  exact squeeze_zero (fun k => lo k t) (fun k => hi k t) hz

theorem distinctLimits (P : ℕ → ℕ → ℝ) (A B : ℕ → ℝ)
    (hp : ∀ k t, 0 ≤ P k t ∧ P k t ≤ 1)
    (ha : ∀ k t, 1-A k*(1/growth)^t ≤ P k t)
    (hb : ∀ k t, P k t ≤ B t / ((k:ℝ)+1)) :
    Tendsto (fun k => limUnder atTop (P k)) atTop (𝓝 1) ∧
    Tendsto (fun t => limUnder atTop (fun k => P k t)) atTop (𝓝 0) := by
  have h : ∀ k, limUnder atTop (P k) = 1 := fun k =>
    (byTime P A ha (fun i t => (hp i t).2) k).limUnder_eq
  have j : ∀ t, limUnder atTop (fun k => P k t) = 0 := fun t =>
    (byContacts P B (fun i t => (hp i t).1) hb t).limUnder_eq
  simp_rw [h,j]
  exact ⟨tendsto_const_nhds,tendsto_const_nhds⟩

-- Weak agreement leaves the copying population at a disadvantage.
theorem earlyLoss (m credit loss l : ℝ) (hm : 0 ≤ m ∧ m ≤ 1/4)
    (hr : credit ≤ 1/1000) (he : 0 ≤ loss ∧ loss ≤ 3/(8*4194304))
    (hl : 0 ≤ l ∧ l ≤ 27/100) :
    l/8*m^2 + (1-l)*loss + credit - 109/20000 ≤ -(1/500) := by
  have h : m^2 ≤ (1/4:ℝ)^2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h hl.1, mul_nonneg hl.1 he.1]

theorem shareStep (a c o : ℝ) (ha : 0 < a ∧ a ≤ 1/3)
    (hc : c + 1/500 ≤ a) (ho : 0 ≤ o) :
    o*c/a ≤ 497/500*o := by
  rw [div_le_iff₀ ha.1]
  have h : c ≤ (497/500)*a := by linarith
  nlinarith only [mul_le_mul_of_nonneg_left h ho]

theorem shortfall (o : ℕ → ℝ) (T : ℕ)
    (h : ∀ i < T, o (i+1) ≤ 497/500*o i) :
    o T ≤ (497/500)^T*o 0 := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [pow_succ', mul_assoc]
    exact (h T (by omega)).trans
      (mul_le_mul_of_nonneg_left (ih (fun i hi => h i (by omega))) (by norm_num))

theorem sampleBound (n : ℕ) (p : ℝ) (hp : 0 ≤ p ∧ p ≤ 1) :
    1-(1-p)^n ≤ n*p := by
  have h := one_add_mul_le_pow (show (-2:ℝ) ≤ -p by linarith) n
  simp only [sub_eq_add_neg] at *
  linarith

theorem sampleRisk (x : ℝ) :
    Tendsto (fun t : ℕ => (497/500:ℝ)^t*x) atTop (𝓝 0) := by
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 497/500)
    (by norm_num : (497:ℝ)/500 < 1)).mul_const x

end
end RaySpark
