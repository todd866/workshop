import Mathlib

/-! First passage of cold, attractive mean-field rotors.
The geometric reduction and physical scope are in CLOCK_RISE.md. -/
namespace ClockRise
noncomputable section
open Set Filter Topology Finset

def diss (r v a K : ℝ) := (1+r)*(a*K-r*v^2) - K*v^2 + (1+r)*K^2

/-- Weighted Cauchy in a rotating frame. c and s are cosine and sine,
w the angular velocity. No square roots at the antipode. -/
theorem tangent (c s w z : ℝ) (h : c^2+s^2=1) :
    0 ≤ (1+c)*z^2 + 2*z*(s*w) + (1-c)*w^2 := by
  have hh := add_nonneg (sq_nonneg ((1+c)*z+s*w)) (sq_nonneg (s*z+(1-c)*w))
  linear_combination hh/2 + (z^2+w^2)/2 * h

/-- The observable acceleration a is at least r times the mean sine
square minus the velocity-weighted cosine. The excess is r times
the squared rate of rotation of the mean's direction. -/
theorem radial_law {ι : Type} [Fintype ι]
    (p c s w : ι → ℝ) (r v a K U C : ℝ)
    (hp : ∀ i, 0 ≤ p i) (hn : ∑ i, p i = 1) (hc : ∀ i, c i ^ 2 + s i ^ 2 = 1)
    (hr : 0 < r) (hk : 0 < K)
    (h1 : ∑ i, p i * c i = r) (h2 : ∑ i, p i * (s i*w i) = -v)
    (h3 : ∑ i, p i * w i ^ 2 = K) (h4 : ∑ i, p i * s i ^ 2 = U)
    (h5 : ∑ i, p i * (c i*w i ^ 2) = C) (ha : r*U-C ≤ a) :
    0 ≤ diss r v a K := by
  have hcs : v^2 ≤ K*U := by
    have h : 0 ≤ ∑ i, (K^2*(p i*s i^2) + 2*K*v*(p i*(s i*w i)) + v^2*(p i*w i^2)) := by
      apply sum_nonneg
      intro i _
      linear_combination mul_nonneg (hp i) (sq_nonneg (K*s i + v*w i))
    simp only [sum_add_distrib, ← mul_sum, h2,h3,h4] at h
    apply le_of_mul_le_mul_left _ hk
    linarith
  have hwt : v^2 ≤ (1+r)*(K-C) := by
    have h : 0 ≤ ∑ i, (v^2*(p i+p i*c i) + 2*v*(1+r)*(p i*(s i*w i)) +
        (1+r)^2*(p i*w i^2 - p i*(c i*w i^2))) := by
      apply sum_nonneg
      intro i _
      linear_combination mul_nonneg (hp i) (tangent (c i) (s i) ((1+r)*w i) v (hc i))
    simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, hn,h1,h2,h3,h5] at h
    apply le_of_mul_le_mul_left _ (show 0 < 1+r by linarith)
    linarith
  unfold diss
  linear_combination mul_le_mul_of_nonneg_left ha (show 0 ≤ (1+r)*K by positivity) +
    mul_le_mul_of_nonneg_left hcs (show 0 ≤ r*(1+r) by positivity) +
    mul_le_mul_of_nonneg_left hwt hk.le

structure Path where
  r : ℝ → ℝ
  v : ℝ → ℝ
  a : ℝ → ℝ
  dr : ∀ t, HasDerivAt r (v t) t
  dv : ∀ t, HasDerivAt v (a t) t
  ca : Continuous a
  seed : 0 < r 0
  cold : v 0 = 0
  launch : 0 < a 0
  law : ∀ t, r 0 < r t → 0 ≤ diss (r t) (v t) (a t) (r t ^ 2 - r 0 ^ 2)

namespace Path
variable (f : Path)

def K (t : ℝ) := f.r t ^ 2 - f.r 0 ^ 2
def Q (t : ℝ) := (f.v t ^ 2 / f.K t) / (1+f.r t)^2 - 2/(1+f.r t)
def initial := f.a 0 / f.r 0 / (1+f.r 0)^2 - 2/(1+f.r 0)

theorem launches : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < f.v t := by
  have h := (f.dv 0).tendsto_slope_zero_right.eventually (lt_mem_nhds f.launch)
  filter_upwards [h, self_mem_nhdsWithin] with t ht ht'
  simp only [zero_add, f.cold, sub_zero, smul_eq_mul] at ht
  exact pos_of_mul_pos_right ht (inv_nonneg.mpr (le_of_lt (show 0 < t from ht')))

theorem q_limit : Tendsto f.Q (𝓝[>] 0) (𝓝 f.initial) := by
  have hr := (f.dr 0).continuousAt.continuousWithinAt (s := Ioi (0:ℝ))
  have hv := (f.dv 0).continuousAt.continuousWithinAt (s := Ioi (0:ℝ))
  have hd := f.ca.continuousAt.continuousWithinAt (s := Ioi (0:ℝ)) (x := 0)
  have hp : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < f.r t := hr.tendsto.eventually (lt_mem_nhds f.seed)
  have hg : Tendsto (fun t => (f.v t)^2 / f.K t) (𝓝[>] 0) (𝓝 (f.a 0 / f.r 0)) := by
    refine HasDerivAt.lhopital_zero_nhdsGT
      (Eventually.of_forall fun t => (f.dv t).pow 2)
      (Eventually.of_forall fun t => ((f.dr t).pow 2).sub_const ((f.r 0)^2))
      ?_ ?_ ?_ ?_
    · filter_upwards [f.launches, hp] with t ht hr'
      positivity
    · simpa [f.cold] using hv.tendsto.pow 2
    · have hh := (hr.tendsto.pow 2).sub (tendsto_const_nhds (x := f.r 0 ^ 2))
      rw [sub_self] at hh
      exact hh
    · apply (hd.tendsto.div hr.tendsto f.seed.ne').congr'
      filter_upwards [f.launches, hp] with t ht hr'
      norm_num
      field_simp
  have h1 := (tendsto_const_nhds (x := (1:ℝ))).add hr.tendsto
  have h2 : 0 < 1 + f.r 0 := by linarith [f.seed]
  exact (hg.div (h1.pow 2) (by positivity)).sub (tendsto_const_nhds.div h1 h2.ne')

theorem q_deriv (t : ℝ) (h : f.r 0 < f.r t) :
    HasDerivAt f.Q
      (2*f.v t*diss (f.r t) (f.v t) (f.a t) (f.K t) /
        ((f.K t)^2 * (1+f.r t)^3)) t := by
  have hr := f.dr t
  have hk : HasDerivAt f.K (2*f.r t*f.v t) t := by
    convert ((f.dr t).pow 2).sub_const ((f.r 0)^2) using 1
    · rfl
    · norm_num
  have hp : 0 < 1+f.r t := by linarith [f.seed]
  have hkp : 0 < f.K t := by unfold K; nlinarith [f.seed]
  have hu := (hr.const_add 1)
  convert ((((f.dv t).pow 2).div hk hkp.ne').div (hu.pow 2)
    (pow_ne_zero 2 hp.ne')).sub ((hasDerivAt_const t (2:ℝ)).div hu hp.ne') using 1
  all_goals first | rfl | (simp only [Pi.div_apply, Pi.pow_apply, diss]; field_simp; ring)

theorem rise (t : ℝ) (hv : ∀ s ∈ Ioo 0 t, 0 < f.v s) :
    StrictMonoOn f.r (Icc 0 t) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun s _ => (f.dr s).continuousAt.continuousWithinAt)
  rw [interior_Icc]
  intro s hs
  rw [(f.dr s).deriv]
  exact hv s hs

theorem q_lower (t : ℝ) (ht : 0 < t) (hv : ∀ s ∈ Ioo 0 t, 0 < f.v s) :
    f.initial ≤ f.Q t := by
  have hgt : ∀ s ∈ Ioc 0 t, f.r 0 < f.r s := fun s hs =>
    f.rise t hv ⟨le_rfl,ht.le⟩ ⟨hs.1.le,hs.2⟩ hs.1
  have hm : MonotoneOn f.Q (Ioc 0 t) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioc _ _)
      (fun s hs => (f.q_deriv s (hgt s hs)).continuousAt.continuousWithinAt)
      (fun s hs => (f.q_deriv s (hgt s (interior_subset hs))).differentiableAt.differentiableWithinAt)
    rw [interior_Ioc]
    intro s hs
    have hr := hgt s ⟨hs.1,hs.2.le⟩
    rw [(f.q_deriv s hr).deriv]
    have hl : 0 ≤ diss (f.r s) (f.v s) (f.a s) (f.K s) := f.law s hr
    have hw := hv s hs
    have hp : 0 < f.r s := f.seed.trans hr
    positivity
  apply le_of_tendsto f.q_limit
  filter_upwards [Ioc_mem_nhdsGT ht] with s hs
  exact hm hs ⟨ht,le_rfl⟩ hs.2

theorem speed (B t : ℝ) (hc : -2/(1+B) ≤ f.initial) (hb : B ≤ 1)
    (ht : 0 < t) (hv : ∀ s ∈ Ioo 0 t, 0 < f.v s) (hs : f.r t < B) :
    (f.r t - f.r 0)^2 * (B - f.r t) ≤ (f.v t)^2 := by
  have hq := hc.trans (f.q_lower t ht hv)
  have hr : f.r 0 < f.r t := f.rise t hv ⟨le_rfl,ht.le⟩ ⟨ht.le,le_rfl⟩ ht
  have hp := f.seed.trans hr
  have h0 : 0 < 1+B := by linarith
  have hk : 0 < f.K t := by unfold K; nlinarith [f.seed]
  have hl : f.K t ≥ (f.r t-f.r 0)^2 := by unfold K; nlinarith [f.seed]
  have hc' : 0 ≤ B - f.r t := by linarith
  have h1 : 0 < 1+f.r t := by linarith
  unfold Q at hq
  field_simp at hq
  have hd : 2 * (1+f.r t) * f.K t * (B-f.r t) ≤ (1+B)*f.v t^2 := by linarith
  apply le_of_mul_le_mul_left _ h0
  refine le_trans ?_ hd
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (by linarith) hl (sq_nonneg _) (by positivity)) hc'

/-- If the height were never reached, a first zero of the speed
would contradict the lower bound. -/
theorem positive_if_missed (B : ℝ) (hc : -2/(1+B) ≤ f.initial) (hb : B ≤ 1)
    (t : ℝ) (ht : 0 < t) (hm : ∀ s ∈ Ioc 0 t, f.r s < B) : 0 < f.v t := by
  obtain ⟨δ,hδ,hsmall⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp f.launches
  change 0 < δ at hδ
  by_contra! hn
  have hlt : δ < t := by
    by_contra! h
    exact hn.not_gt (hsmall ⟨ht,h⟩)
  have hv : Continuous f.v := continuous_iff_continuousAt.mpr fun x => (f.dv x).continuousAt
  have hcomp := (isCompact_Icc (a := δ) (b := t)).inter_right
    (isClosed_le hv (continuous_const (y := (0 : ℝ))))
  obtain ⟨b,⟨hbi,hbv⟩,hmin⟩ := hcomp.exists_isMinOn
    ⟨t,⟨hlt.le,le_rfl⟩,hn⟩ continuous_id.continuousOn
  have hb0 : 0 < b := hδ.trans_le hbi.1
  have hpos : ∀ s ∈ Ioo 0 b, 0 < f.v s := by
    intro s hs
    rcases le_or_gt s δ with hh|hh
    · exact hsmall ⟨hs.1,hh⟩
    · by_contra! h
      exact hs.2.not_ge (hmin (a := s) ⟨⟨hh.le,hs.2.le.trans hbi.2⟩,h⟩)
  have hv' : 0 ≤ f.v b := by
    apply ge_of_tendsto (hv.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Iio b)))
    filter_upwards [Ioo_mem_nhdsLT hb0] with s hs
    exact (hpos s hs).le
  have hzero : f.v b = 0 := le_antisymm hbv hv'
  have hgt : f.r 0 < f.r b := f.rise b hpos ⟨le_rfl,hb0.le⟩ ⟨hb0.le,le_rfl⟩ hb0
  have hlow := f.speed B b hc hb hb0 hpos (hm b ⟨hb0,hbi.2⟩)
  rw [hzero,zero_pow (by decide : (2:ℕ) ≠ 0)] at hlow
  exact hlow.not_gt (mul_pos (sq_pos_of_pos (sub_pos.mpr hgt)) (sub_pos.mpr (hm b ⟨hb0,hbi.2⟩)))

/-- Finite first passage, including the endpoint where the speed
bound permits a turn. -/
theorem reaches (B : ℝ) (hc : -2/(1+B) ≤ f.initial) (hb : B ≤ 1) :
    ∃ t > 0, B ≤ f.r t := by
  by_contra! hm
  have hp : ∀ t > 0, 0 < f.v t := fun t ht =>
    f.positive_if_missed B hc hb t ht fun s hs => hm s hs.1
  have ha : ∀ t : ℝ, ∀ s ∈ Set.Ioo 0 t, 0 < f.v s := fun _ s hs => hp s hs.1
  have hr : f.r 0 < f.r 1 := f.rise 1 (ha 1) ⟨le_rfl,by norm_num⟩
    ⟨by norm_num,le_rfl⟩ one_pos
  let d := f.r 1 - f.r 0
  have hd : 0 < d := sub_pos.mpr hr
  let g := fun t => Real.sqrt (B - f.r t) + d*t/2
  have hder : ∀ t ≥ 1, HasDerivAt g
      (-f.v t / (2*Real.sqrt (B-f.r t)) + d/2) t := by
    intro t ht
    have hh := hm t (by linarith)
    convert (((f.dr t).const_sub B).sqrt (sub_ne_zero.mpr hh.ne')).add
      (((hasDerivAt_id' t).const_mul d).div_const 2) using 1
    ring
  have hg : AntitoneOn g (Ici 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _)
      (fun s hs => (hder s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hder s (interior_subset hs)).differentiableAt.differentiableWithinAt)
    intro s hs
    have hs1 : 1 ≤ s := interior_subset hs
    have hs0 : 0 < s := by linarith
    have hu : f.r 1 ≤ f.r s := (f.rise s (ha s)).monotoneOn
      ⟨zero_le_one,hs1⟩ ⟨hs0.le,le_rfl⟩ hs1
    have hw := f.speed B s hc hb hs0 (ha s) (hm s hs0)
    have hh : 0 < B-f.r s := sub_pos.mpr (hm s hs0)
    have hd' : d ≤ f.r s - f.r 0 := sub_le_sub_right hu _
    have hl : (d*Real.sqrt (B-f.r s))^2 ≤ (f.v s)^2 := by
      rw [mul_pow, Real.sq_sqrt hh.le]
      exact le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hd.le hd' 2) hh.le) hw
    have hvel : d*Real.sqrt (B-f.r s) ≤ f.v s := le_of_sq_le_sq hl (hp s hs0).le
    rw [(hder s hs1).deriv, neg_div, neg_add_eq_sub, sub_nonpos, div_le_div_iff₀ (by norm_num) (by positivity)]
    linarith
  let T := 1 + 2*(Real.sqrt (B-f.r 1)+1)/d
  have hT : 1 ≤ T := le_add_of_nonneg_right (by positivity)
  have hbound := hg (show 1 ∈ Set.Ici (1:ℝ) from Set.mem_Ici.mpr le_rfl) (show T ∈ Ici (1:ℝ) from hT) hT
  have he : d*T/2 = d/2 + Real.sqrt (B-f.r 1) + 1 := by
    unfold T
    field_simp
    ring
  unfold g at hbound
  linarith [Real.sqrt_nonneg (B-f.r T)]

/-- Explicit height for prescribed initial tangential variance. -/
theorem first_height (u : ℝ) (hu : 0 < u) (hb : u ≤ 1 - f.r 0 ^ 2)
    (h0 : f.a 0 = f.r 0 * u) :
    ∃ t > 0, f.r 0 + (1+f.r 0)*u/(2*(1+f.r 0)-u) ≤ f.r t := by
  have hr := f.seed
  have hd : 0 < 2*(1+f.r 0) - u := by nlinarith
  have hp : 0 < 1+f.r 0 := by linarith
  have hh : 0 < 1 + (f.r 0 + (1+f.r 0)*u/(2*(1+f.r 0)-u)) := by positivity
  apply f.reaches
  · unfold initial
    rw [h0]
    apply le_of_eq
    field_simp
    ring
  · rw [← le_sub_iff_add_le', div_le_iff₀ hd]
    nlinarith

theorem isotropic (h0 : f.a 0 = f.r 0 / 2) (hr : f.r 0 ^ 2 ≤ 1/2) :
    ∃ t > 0, 1/3 ≤ f.r t := by
  obtain ⟨t,ht,hb⟩ := f.first_height (1/2) (by norm_num) (by linarith) (by linarith)
  refine ⟨t,ht,le_trans ?_ hb⟩
  have hp := f.seed
  rw [← sub_le_iff_le_add', le_div_iff₀ (by linarith)]
  nlinarith

theorem iso_initial (h0 : f.a 0 = f.r 0 / 2) :
    -3/2 ≤ f.initial := by
  have hr := f.seed
  have hh : 0 < 1 + f.r 0 := by linarith
  unfold initial
  rw [h0]
  field_simp
  nlinarith

theorem clock_slope (r y : ℝ) (hr : 0 < r) (hb : r ≤ 1/4)
    (hy : 0 ≤ y) (hw : (1+r)*(1-3*r)/2 ≤ y^2) :
    1 ≤ Real.sqrt 2*y + 8*r*y := by
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have hp := Real.sqrt_nonneg 2
  have hl : 1 ≤ 2*Real.sqrt 2*y := by
    have hh : 1/8 ≤ y^2 := by nlinarith [mul_nonneg hr.le (sub_nonneg.mpr hb)]
    have hu : (1:ℝ)^2 ≤ (2*Real.sqrt 2*y)^2 := by
      rw [mul_pow,mul_pow,hs]
      linarith
    exact le_of_sq_le_sq hu (by positivity)
  have hx : 1/2 - y^2 ≤ 11/8*r := by nlinarith
  have hd : 0 < Real.sqrt 2 := by positivity
  by_cases h : 1 ≤ Real.sqrt 2*y
  · nlinarith
  have h1 : 0 < 1-Real.sqrt 2*y := by linarith
  have h2 : 3/2 * (1-Real.sqrt 2*y) ≤ 11/4*r := by
    have hh := mul_le_mul_of_nonneg_right (show 3/2 ≤ 1+Real.sqrt 2*y by linarith) h1.le
    nlinarith [congrArg (fun z : ℝ => z*y^2) hs]
  have h3 : 1 ≤ 4*y := by
    by_contra! hv
    nlinarith [mul_le_mul_of_nonneg_right (show Real.sqrt 2 ≤ 2 by nlinarith) hy]
  nlinarith [mul_le_mul_of_nonneg_left h3 hr.le]

def delay (t : ℝ) :=
  Real.sqrt 2 * Real.log ((f.r t + Real.sqrt (f.K t))/f.r 0) + 8 * Real.sqrt (f.K t) - t

theorem delay_derivative (t : ℝ) (hr : f.r 0 < f.r t) :
    HasDerivAt f.delay
      (Real.sqrt 2*(f.v t/Real.sqrt (f.K t)) + 8*f.r t*(f.v t/Real.sqrt (f.K t)) - 1) t := by
  have hp := f.seed
  have hk : 0 < f.K t := by unfold K; nlinarith
  have hrt := hp.trans hr
  have hs : 0 < Real.sqrt (f.K t) := by positivity
  have hq : 0 < (f.r t + Real.sqrt (f.K t))/f.r 0 := by positivity
  have hd : HasDerivAt f.K (2*f.r t*f.v t) t := by
    convert ((f.dr t).pow 2).sub_const ((f.r 0)^2) using 1
    · rfl
    · norm_num
  have hv := hd.sqrt hk.ne'
  have hu := (((f.dr t).add hv).div_const (f.r 0)).log hq.ne'
  convert (((hu.const_mul (Real.sqrt 2)).add (hv.const_mul 8)).sub (hasDerivAt_id' t)) using 1
  all_goals first | rfl | (simp only [Pi.add_apply]; field_simp; ring)

theorem delay_bound (t : ℝ) (ht : 0 < t) (ha : f.a 0 = f.r 0/2)
    (hb : ∀ s ∈ Ioc 0 t, f.r s ≤ 1/4) :
    t ≤ Real.sqrt 2 * Real.log ((1/2)/f.r 0) + 2 := by
  have hi : -2/(1+(1/3:ℝ)) ≤ f.initial := by linarith [f.iso_initial ha]
  have hpos : ∀ s ∈ Ioc 0 t, 0 < f.v s := by
    intro s hs
    apply f.positive_if_missed (1/3) hi (by norm_num) s hs.1
    intro x hx
    linarith [hb x ⟨hx.1,hx.2.trans hs.2⟩]
  have hv : ∀ s ∈ Ioo 0 t, 0 < f.v s := fun s hs => hpos s ⟨hs.1,hs.2.le⟩
  have hr : ∀ s ∈ Ioc 0 t, f.r 0 < f.r s := fun s hs =>
    f.rise t hv ⟨le_rfl,ht.le⟩ ⟨hs.1.le,hs.2⟩ hs.1
  have he := f.seed
  have hc : ContinuousOn f.delay (Icc 0 t) := by
    intro s hs
    have hh : 0 < f.r s := he.trans_le ((f.rise t hv).monotoneOn ⟨le_rfl,ht.le⟩ hs hs.1)
    have h1 : ContinuousAt f.r s := (f.dr s).continuousAt
    have h2 : ContinuousAt (fun x => Real.sqrt (f.K x)) s :=
      ((h1.pow 2).sub continuousAt_const).sqrt
    have h3 := ((h1.add h2).div_const (f.r 0)).log
      (show (f.r s + Real.sqrt (f.K s))/f.r 0 ≠ 0 by positivity)
    exact ((h3.const_mul _).add (h2.const_mul _) |>.sub continuousAt_id).continuousWithinAt
  have hm : MonotoneOn f.delay (Icc 0 t) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) hc
    · rw [interior_Icc]
      exact fun s hs => (f.delay_derivative s (hr s ⟨hs.1,hs.2.le⟩)).differentiableAt.differentiableWithinAt
    rw [interior_Icc]
    intro s hs
    have hst : s ∈ Ioc 0 t := ⟨hs.1,hs.2.le⟩
    have hh := hr s hst
    have hp := he.trans hh
    have hq := (f.iso_initial ha).trans (f.q_lower s hs.1
      (fun x hx => hv x ⟨hx.1,hx.2.trans hs.2⟩))
    have hk : 0 < f.K s := by unfold K; nlinarith
    have hs1 := hpos s hst
    rw [(f.delay_derivative s hh).deriv, sub_nonneg]
    apply clock_slope _ _ hp (hb s hst) (by positivity)
    rw [div_pow, Real.sq_sqrt hk.le]
    unfold Q at hq
    have hl : 0 < 1+f.r s := by linarith
    field_simp at hq ⊢
    linarith
  have hout := hm (show 0 ∈ Icc (0:ℝ) t from ⟨le_rfl,ht.le⟩)
    (show t ∈ Icc (0:ℝ) t from ⟨ht.le,le_rfl⟩) ht.le
  have ht' := hr t ⟨ht,le_rfl⟩
  have hs' := hb t ⟨ht,le_rfl⟩
  have hu : Real.sqrt (f.K t) ≤ f.r t := by
    apply Real.sqrt_le_iff.mpr
    unfold K
    constructor <;> nlinarith
  have hlog := Real.log_le_log
    (show 0 < (f.r t + Real.sqrt (f.K t))/f.r 0 by
      have := he.trans ht'
      positivity)
    (div_le_div_of_nonneg_right (show f.r t + Real.sqrt (f.K t) ≤ 1/2 by linarith) he.le)
  have hzero : f.delay 0 = 0 := by simp [delay,K,div_self he.ne']
  rw [hzero] at hout
  unfold delay at hout
  linarith [mul_le_mul_of_nonneg_left hlog (Real.sqrt_nonneg 2)]

end Path

/-- Finite attractive rotors in the frame of their collective phase.
The signed angular velocities w are measured in the inertial frame.
om is the angular velocity of the frame, allowed to vary. -/
structure Flow (ι : Type) [Fintype ι] where
  p : ι → ℝ
  c : ι → ℝ → ℝ
  s : ι → ℝ → ℝ
  w : ι → ℝ → ℝ
  om : ℝ → ℝ
  r : ℝ → ℝ
  weights : ∀ i, 0 ≤ p i
  norm : ∑ i, p i = 1
  circle : ∀ i t, c i t ^ 2 + s i t ^ 2 = 1
  realPart : ∀ t, ∑ i, p i * c i t = r t
  imagPart : ∀ t, ∑ i, p i * s i t = 0
  dc : ∀ i t, HasDerivAt (c i) (-s i t * (w i t - om t)) t
  ds : ∀ i t, HasDerivAt (s i) (c i t * (w i t - om t)) t
  dw : ∀ i t, HasDerivAt (w i) (-r t * s i t) t
  regular : Continuous om
  cold : ∀ i, w i 0 = 0
  seed : 0 < r 0
  variance : 0 < ∑ i, p i * (s i 0)^2

namespace Flow
variable {ι : Type} [Fintype ι] (f : Flow ι)

def v (t : ℝ) := -∑ i, f.p i * (f.s i t * f.w i t)
def K (t : ℝ) := ∑ i, f.p i * f.w i t ^ 2
def U (t : ℝ) := ∑ i, f.p i * f.s i t ^ 2
def C (t : ℝ) := ∑ i, f.p i * (f.c i t * f.w i t ^ 2)
def acc (t : ℝ) := f.r t*f.U t - f.C t + f.r t*(f.om t)^2

theorem dr (t : ℝ) : HasDerivAt f.r (f.v t) t := by
  have h := HasDerivAt.fun_sum (u := Finset.univ) fun i _ => (f.dc i t).const_mul (f.p i)
  rw [show f.r = (fun x => ∑ i, f.p i * f.c i x) from funext fun x => (f.realPart x).symm]
  convert h using 1
  unfold v
  nth_rw 1 [← add_zero (-∑ i, f.p i * (f.s i t * f.w i t))]
  rw [show (0:ℝ) = f.om t * ∑ i, f.p i * f.s i t by rw [f.imagPart,mul_zero],
    Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem tangential (t : ℝ) : ∑ i, f.p i * (f.c i t*f.w i t) = f.om t*f.r t := by
  have h := HasDerivAt.fun_sum (u := Finset.univ) fun i _ => (f.ds i t).const_mul (f.p i)
  have hj : (fun x => ∑ i, f.p i * f.s i x) = fun _ => (0 : ℝ) := funext f.imagPart
  rw [hj] at h
  have hh := h.unique (hasDerivAt_const t (0:ℝ))
  apply sub_eq_zero.mp
  rw [← hh, ← f.realPart, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem dv (t : ℝ) : HasDerivAt f.v (f.acc t) t := by
  have h := (HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    ((f.ds i t).mul (f.dw i t)).const_mul (f.p i)).neg
  convert h using 1
  rfl
  unfold acc U C
  rw [show f.r t * f.om t ^ 2 = f.om t * (f.om t * f.r t) by ring, ← f.tangential,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem energy (t : ℝ) : f.K t = f.r t^2 - f.r 0^2 := by
  have h : ∀ x, HasDerivAt (fun u => f.K u - f.r u^2) 0 x := by
    intro x
    have hd := HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
      ((f.dw i x).pow 2).const_mul (f.p i)
    convert hd.sub ((f.dr x).pow 2) using 1
    rfl
    symm
    apply sub_eq_zero.mpr
    unfold v
    rw [mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    norm_num
    ring
  have hn := is_const_of_deriv_eq_zero (fun x => (h x).differentiableAt)
    (fun x => (h x).deriv) t 0
  have hz : f.K 0 = 0 := by simp [K, f.cold]
  linarith

theorem launch_rate : f.acc 0 = f.r 0*f.U 0 := by
  have h := f.tangential 0
  simp only [f.cold, mul_zero, Finset.sum_const_zero] at h
  have hz := (mul_eq_zero.mp h.symm).resolve_right f.seed.ne'
  simp [acc, C, f.cold, hz]

theorem ca : Continuous f.acc := by
  have hw : ∀ i, Continuous (f.w i) := fun i => continuous_iff_continuousAt.mpr
    fun t => (f.dw i t).continuousAt
  have hc : ∀ i, Continuous (f.c i) := fun i => continuous_iff_continuousAt.mpr
    fun t => (f.dc i t).continuousAt
  have hs : ∀ i, Continuous (f.s i) := fun i => continuous_iff_continuousAt.mpr
    fun t => (f.ds i t).continuousAt
  have hr := continuous_iff_continuousAt.mpr fun t => (f.dr t).continuousAt
  have ho := f.regular
  unfold acc C U
  fun_prop

def path : Path where
  r := f.r
  v := f.v
  a := f.acc
  dr := f.dr
  dv := f.dv
  ca := f.ca
  seed := f.seed
  cold := by simp [v,f.cold]
  launch := by rw [f.launch_rate]; exact mul_pos f.seed f.variance
  law := by
    intro t ht
    have hp := f.seed.trans ht
    exact radial_law f.p (fun i => f.c i t) (fun i => f.s i t)
      (fun i => f.w i t) _ _ _ _ (f.U t) (f.C t)
      f.weights f.norm (fun i => f.circle i t) hp (by nlinarith [f.seed])
      (f.realPart t) (by simp [v]) (f.energy t) rfl rfl
      (by unfold acc; exact le_add_of_nonneg_right (by positivity))

theorem variance_bound : f.U 0 ≤ 1 - f.r 0 ^ 2 := by
  have h : 0 ≤ ∑ i, (f.p i - f.p i * f.s i 0 ^ 2 -
      2*f.r 0*(f.p i*f.c i 0) + f.r 0 ^ 2 * f.p i) := by
    apply Finset.sum_nonneg
    intro i _
    linear_combination mul_nonneg (f.weights i) (sq_nonneg (f.c i 0 - f.r 0)) +
      f.p i * (f.circle i 0)
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, f.realPart, f.norm] at h
  unfold U
  linarith

theorem collective_alignment :
    ∃ t > 0, f.r 0 + (1+f.r 0)*f.U 0/(2*(1+f.r 0)-f.U 0) ≤ f.r t :=
  f.path.first_height (f.U 0) f.variance f.variance_bound f.launch_rate

theorem one_third (hu : f.U 0 = 1/2) :
    ∃ t > 0, 1/3 ≤ f.r t := by
  apply f.path.isotropic
  · change f.acc 0 = f.r 0 / 2
    rw [f.launch_rate,hu]
    ring
  · change f.r 0 ^ 2 ≤ 1/2
    linarith [f.variance_bound]

/-- Uniform timing bound from the rotor hypotheses, for a seed
with isotropic second moment. No first-passage assumption is supplied. -/
theorem timed_alignment (hu : f.U 0 = 1/2) (hr : f.r 0 < 1/4) :
    ∃ t > 0, t ≤ Real.sqrt 2 * Real.log ((1/2)/f.r 0) + 2 ∧ f.r t = 1/4 := by
  let T := Real.sqrt 2 * Real.log ((1/2)/f.r 0) + 2
  have hp := f.seed
  have hh := Real.log_nonneg (show 1 ≤ (1/2)/f.r 0 by
    rw [le_div_iff₀ hp]; linarith)
  have ht : 0 < T := by unfold T; positivity
  have hh' : f.path.a 0 = f.path.r 0 / 2 := by
    change f.acc 0 = f.r 0 / 2
    rw [f.launch_rate,hu]
    ring
  have hc : Continuous f.r := continuous_iff_continuousAt.mpr fun t => (f.dr t).continuousAt
  suffices hex : ∃ s ∈ Ioc 0 T, 1/4 ≤ f.r s by
    obtain ⟨s,hs,hb⟩ := hex
    obtain ⟨t,hts,heq⟩ := intermediate_value_Icc hs.1.le hc.continuousOn
      (show (1/4 : ℝ) ∈ Icc (f.r 0) (f.r s) from ⟨hr.le,hb⟩)
    have h0 : 0 < t := lt_of_le_of_ne hts.1 (by
      intro he
      subst t
      exact hr.ne heq)
    exact ⟨t,h0,hts.2.trans hs.2,heq⟩
  by_contra! h
  have hT : f.r T < 1/4 := h T ⟨ht,le_rfl⟩
  have hn : ∀ᶠ s in 𝓝[>] T, f.r s < 1/4 :=
    (hc.continuousAt.continuousWithinAt (x := T) (s := Ioi T)).tendsto.eventually
      (gt_mem_nhds hT)
  obtain ⟨s,hs,hsmall⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hn
  change T < s at hs
  refine hs.not_ge (f.path.delay_bound s (ht.trans hs) hh' ?_)
  intro x hx
  change f.r x ≤ 1/4
  rcases le_or_gt x T with hle|hlt
  · exact (h x ⟨hx.1,hle⟩).le
  · exact le_of_lt (hsmall ⟨hlt,hx.2⟩)

end Flow
end
end ClockRise
#print axioms ClockRise.tangent
#print axioms ClockRise.radial_law
#print axioms ClockRise.Path.launches
#print axioms ClockRise.Path.q_limit
#print axioms ClockRise.Path.q_deriv
#print axioms ClockRise.Path.rise
#print axioms ClockRise.Path.q_lower
#print axioms ClockRise.Path.speed
#print axioms ClockRise.Path.positive_if_missed
#print axioms ClockRise.Path.reaches
#print axioms ClockRise.Path.first_height
#print axioms ClockRise.Path.isotropic
#print axioms ClockRise.Path.iso_initial
#print axioms ClockRise.Path.clock_slope
#print axioms ClockRise.Path.delay_derivative
#print axioms ClockRise.Path.delay_bound
#print axioms ClockRise.Flow.dr
#print axioms ClockRise.Flow.tangential
#print axioms ClockRise.Flow.dv
#print axioms ClockRise.Flow.energy
#print axioms ClockRise.Flow.launch_rate
#print axioms ClockRise.Flow.ca
#print axioms ClockRise.Flow.variance_bound
#print axioms ClockRise.Flow.collective_alignment
#print axioms ClockRise.Flow.one_third
#print axioms ClockRise.Flow.timed_alignment
