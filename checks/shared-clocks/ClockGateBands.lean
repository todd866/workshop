import Mathlib

/-! Receiver-only gates. Spatial dimension is three. An emitter at twice
lookback x illuminates a shell of outer radius x/2 and thickness one. -/
namespace ClockGateBands
noncomputable section
open Real MeasureTheory Set Filter Topology

def J (b x : ℝ) :=
  (b*(2*x+b)*(max (x-b) 0)^2 - 2*(b^2+2*b*(x-1)-3)*(max (x-b-1) 0)^2 +
    b*(2*(x-2)+b)*(max (x-b-2) 0)^2)/6

def lo (b z : ℝ) := b/6 * (z/(b-1+z))^2 * (3*b+2*z)
def hi (b z : ℝ) := b/6 * (z^2*(3*b-2*z)) / (b+1-z)^2

theorem fresh {b x : ℝ} (h : x ≤ b) : J b x = 0 := by
  unfold J
  rw [max_eq_right (by linarith : x-b ≤ 0), max_eq_right (by linarith : x-b-1 ≤ 0),
    max_eq_right (by linarith : x-b-2 ≤ 0)]
  ring

theorem old {b x : ℝ} (h : b+2 ≤ x) : J b x = (x-1)^2 := by
  unfold J
  rw [max_eq_left (by linarith : 0 ≤ x-b), max_eq_left (by linarith : 0 ≤ x-b-1),
    max_eq_left (by linarith : 0 ≤ x-b-2)]
  ring

theorem rising {b x : ℝ} (hb : 1 < b) (h : b ≤ x) (j : x ≤ b+1) :
    J b x = (x-1)^2 * lo b (x-b) := by
  unfold J lo
  rw [max_eq_left (by linarith : 0 ≤ x-b), max_eq_right (by linarith : x-b-1 ≤ 0),
    max_eq_right (by linarith : x-b-2 ≤ 0)]
  have hn : b-1+(x-b) ≠ 0 := by linarith
  field_simp
  ring

theorem falling {b x : ℝ} (hb : 1 < b) (h : b+1 ≤ x) (j : x ≤ b+2) :
    J b x = (x-1)^2 * (1-hi b (b+2-x)) := by
  unfold J hi
  rw [max_eq_left (by linarith : 0 ≤ x-b), max_eq_left (by linarith : 0 ≤ x-b-1),
    max_eq_right (by linarith : x-b-2 ≤ 0)]
  have hn : b+1-(b+2-x) ≠ 0 := by linarith
  field_simp
  ring

theorem lo_mono {b : ℝ} (hb : 1 < b) : StrictMonoOn (lo b) (Icc 0 1) := by
  intro x hx y hy h
  have x0 := hx.1
  have y0 := hy.1
  have hb0 : 0 < b := by linarith
  have hd : 0 < b-1+x := by linarith
  have he : 0 < b-1+y := by linarith
  have lt : x/(b-1+x) < y/(b-1+y) := by
    apply (div_lt_div_iff₀ hd he).mpr
    linarith [mul_pos (sub_pos.mpr hb) (sub_pos.mpr h)]
  unfold lo
  apply lt_of_lt_of_le (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left
    (pow_lt_pow_left₀ lt (by positivity) (by decide : 2 ≠ 0)) (by positivity : 0 < b/6))
    (by positivity : 0 < 3*b+2*x))
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

theorem hi_mono {b : ℝ} (hb : 1 < b) : StrictMonoOn (hi b) (Icc 0 1) := by
  intro x hx y hy h
  obtain ⟨x0,x1⟩ := hx
  obtain ⟨y0,y1⟩ := hy
  have hb0 : 0 < b := by linarith
  have hd : 0 < b+1-x := by linarith
  have he : 0 < b+1-y := by linarith
  have aux : 0 < 3*b*(y+x)-2*(y^2+x*y+x^2) := by
    have s1 := mul_nonneg x0 (sub_nonneg.mpr x1)
    have s2 := mul_nonneg y0 (sub_nonneg.mpr y1)
    have s3 := mul_nonneg x0 (sub_nonneg.mpr y1)
    have s4 := mul_nonneg y0 (sub_nonneg.mpr x1)
    linarith [mul_pos (sub_pos.mpr hb) (show 0 < y+x by linarith)]
  have step : x^2*(3*b-2*x) < y^2*(3*b-2*y) := by
    linarith [mul_pos (sub_pos.mpr h) aux]
  unfold hi
  apply lt_of_lt_of_le (div_lt_div_of_pos_right (mul_lt_mul_of_pos_left step
    (by positivity : 0 < b/6)) (by positivity : 0 < (b+1-x)^2))
  have hp : 0 ≤ 3*b-2*y := by linarith
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_left₀ he.le (by linarith) 2)

def clip (x : ℝ) := min 1 (max 0 x)
def S (b x : ℝ) := lo b (clip (x-b)) + hi b 1 - hi b (clip (b+2-x))

theorem clip_mem (x : ℝ) : clip x ∈ Icc (0:ℝ) 1 :=
  ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

theorem clip_mono : Monotone clip :=
  fun _ _ e => min_le_min le_rfl (max_le_max le_rfl e)

theorem clip_left {x : ℝ} (h : x ≤ 0) : clip x = 0 := by
  simp [clip, max_eq_left h]

theorem clip_mid {x : ℝ} (h : 0 ≤ x) (g : x ≤ 1) : clip x = x := by
  rw [clip, max_eq_right h, min_eq_right g]

theorem clip_right {x : ℝ} (h : 1 ≤ x) : clip x = 1 :=
  min_eq_left (h.trans (le_max_right _ _))

theorem join {b : ℝ} (hb : 1 < b) : lo b 1 + hi b 1 = 1 := by
  have hp : 0 < b := by linarith
  unfold lo hi
  rw [sub_add_cancel, add_sub_cancel_right]
  field_simp
  ring

theorem s_left {b x : ℝ} (h : x ≤ b) : S b x = 0 := by
  rw [S, clip_left (by linarith : x-b ≤ 0), clip_right (by linarith : 1 ≤ b+2-x)]
  simp [lo]

theorem s_right {b x : ℝ} (hb : 1 < b) (h : b+2 ≤ x) : S b x = 1 := by
  rw [S, clip_right (by linarith : 1 ≤ x-b), clip_left (by linarith : b+2-x ≤ 0), join hb]
  simp [hi]

theorem s_mono {b : ℝ} (hb : 1 < b) : Monotone (S b) := by
  intro x y h
  apply sub_le_sub
  · exact add_le_add_left ((lo_mono hb).monotoneOn (clip_mem _) (clip_mem _)
      (clip_mono (by linarith))) _
  · exact (hi_mono hb).monotoneOn (clip_mem _) (clip_mem _) (clip_mono (by linarith))

theorem s_range {b : ℝ} (hb : 1 < b) (x : ℝ) : 0 ≤ S b x ∧ S b x ≤ 1 := by
  constructor
  · by_cases h : x ≤ b
    · exact (s_left h).ge
    · exact (s_left (le_refl b)).symm.le.trans (s_mono hb (le_of_not_ge h))
  · by_cases h : b+2 ≤ x
    · exact (s_right hb h).le
    · exact (s_mono hb (le_of_not_ge h)).trans (s_right hb (le_refl _)).le

theorem shell_formula {b : ℝ} (hb : 1 < b) (x : ℝ) :
    J b x = (x-1)^2 * S b x := by
  by_cases e : x ≤ b
  · rw [s_left e,fresh e,mul_zero]
  by_cases f : b+2 ≤ x
  · rw [s_right hb f,old f,mul_one]
  by_cases g : x ≤ b+1
  · rw [rising hb (by linarith) g, S, clip_mid (by linarith : 0 ≤ x-b) (by linarith),
      clip_right (by linarith : 1 ≤ b+2-x),add_sub_cancel_right]
  · rw [falling hb (by linarith) (by linarith), S, clip_right (by linarith : 1 ≤ x-b),
      clip_mid (by linarith : 0 ≤ b+2-x) (by linarith),join hb]

def band (a b x : ℝ) := J a x - J b x
def A := band 2 4
def B := band 4 8
def C := band 8 10

theorem band_cont (a b : ℝ) : Continuous (band a b) := by
  unfold band J
  fun_prop

theorem band_off {a b x : ℝ} (h : a ≤ b) (out : x ∉ Ioo a (b+2)) : band a b x = 0 := by
  unfold band
  by_cases g : x ≤ a
  · rw [fresh g, fresh (g.trans h), sub_self]
  · have e : b+2 ≤ x := le_of_not_gt (fun j => out ⟨lt_of_not_ge g,j⟩)
    rw [old (by linarith : a+2 ≤ x), old e, sub_self]

theorem s_interior {b x : ℝ} (hb : 1 < b) (hx : b < x) (he : x < b+2) :
    0 < S b x ∧ S b x < 1 := by
  have l : 0 < clip (x-b) := lt_min zero_lt_one (lt_max_of_lt_right (by linarith))
  have r : 0 < clip (b+2-x) := lt_min zero_lt_one (lt_max_of_lt_right (by linarith))
  have hl := lo_mono hb (left_mem_Icc.mpr zero_le_one) (clip_mem _) l
  have hr := hi_mono hb (left_mem_Icc.mpr zero_le_one) (clip_mem _) r
  rw [show lo b 0 = 0 by simp [lo]] at hl
  rw [show hi b 0 = 0 by simp [hi]] at hr
  have u := (lo_mono hb).monotoneOn (clip_mem (x-b)) (right_mem_Icc.mpr zero_le_one)
    (clip_mem _).2
  have v := (hi_mono hb).monotoneOn (clip_mem (b+2-x)) (right_mem_Icc.mpr zero_le_one)
    (clip_mem _).2
  unfold S
  constructor <;> linarith [join hb]

theorem s_pos {b x : ℝ} (hb : 1 < b) (hx : b < x) : 0 < S b x := by
  rcases lt_or_ge x (b+2) with e | e
  · exact (s_interior hb hx e).1
  · rw [s_right hb e]; norm_num

theorem s_lt {b x : ℝ} (hb : 1 < b) (hx : x < b+2) : S b x < 1 := by
  rcases lt_or_ge b x with e | e
  · exact (s_interior hb e hx).2
  · rw [s_left e]; norm_num

theorem band_pos {a b x : ℝ} (ha : 1 < a) (hab : a+2 ≤ b)
    (hx : x ∈ Ioo a (b+2)) : 0 < band a b x := by
  have hb : 1 < b := by linarith
  rw [band,shell_formula ha,shell_formula hb,← mul_sub]
  have l := hx.1
  apply mul_pos (sq_pos_of_pos (by linarith))
  apply sub_pos.mpr
  rcases le_or_gt x b with e | e
  · rw [s_left e]; exact s_pos ha l
  · rw [s_right ha (by linarith : a+2 ≤ x)]; exact s_lt hb hx.2

/-- The left overlap has a nondecreasing ratio B/A, without division
at a support endpoint. -/
theorem left_order {x y : ℝ} (h : x ≤ y) (e : y ≤ 7) : B x * A y ≤ B y * A x := by
  have hn : S 4 x * S 2 y ≤ S 4 y * S 2 x := by
    rcases le_or_gt x 4 with p | p
    · rw [s_left p,zero_mul]
      exact mul_nonneg (s_range (by norm_num : (1:ℝ)<4) y).1 (s_range (by norm_num : (1:ℝ)<2) x).1
    · rw [s_right (by norm_num : (1:ℝ)<2) (by linarith : 2+2 ≤ y),
        s_right (by norm_num : (1:ℝ)<2) (by linarith : 2+2 ≤ x),mul_one,mul_one]
      exact s_mono (by norm_num) h
  unfold A B band
  rw [fresh (show x ≤ 8 by linarith), fresh (show y ≤ 8 by linarith)]
  simp only [shell_formula (by norm_num : (1:ℝ)<4), shell_formula (by norm_num : (1:ℝ)<2)]
  linarith only [mul_le_mul_of_nonneg_left hn (mul_nonneg (sq_nonneg (x-1)) (sq_nonneg (y-1)))]

theorem right_order {x y : ℝ} (h : x ≤ y) (e : 7 ≤ x) : C x * B y ≤ C y * B x := by
  have hn : (1-S 10 x) * (1-S 8 y) ≤ (1-S 10 y) * (1-S 8 x) := by
    rcases le_or_gt y 10 with p | p
    · rw [s_left p, s_left (h.trans p), sub_zero, one_mul, one_mul]
      exact sub_le_sub_left (s_mono (by norm_num) h) _
    · rw [s_right (by norm_num : (1:ℝ)<8) (by linarith : 8+2 ≤ y), sub_self, mul_zero]
      exact mul_nonneg (sub_nonneg.mpr (s_range (by norm_num : (1:ℝ)<10) y).2)
        (sub_nonneg.mpr (s_range (by norm_num : (1:ℝ)<8) x).2)
  unfold B C band
  rw [old (show 4+2 ≤ x by linarith), old (show 4+2 ≤ y by linarith)]
  simp only [shell_formula (by norm_num : (1:ℝ)<8), shell_formula (by norm_num : (1:ℝ)<10)]
  linarith only [mul_le_mul_of_nonneg_left hn (mul_nonneg (sq_nonneg (x-1)) (sq_nonneg (y-1)))]

theorem band_int {g : ℝ → ℝ} (hg : Continuous g) {a b : ℝ} (h : a ≤ b) :
    Integrable (fun x => band a b x * g x) := by
  apply ((band_cont a b).mul hg).integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := a) (b := b+2))
  intro x hx
  by_contra he
  exact hx (by simp [band_off h (show x ∉ Ioo a (b+2) from fun p => he ⟨p.1.le,p.2.le⟩)])

theorem band_root {g : ℝ → ℝ} (hg : Continuous g) {a b : ℝ} (ha : 1 < a)
    (hab : a+2 ≤ b) (hz : ∫ x, band a b x * g x = 0) :
    ∃ x ∈ Ioo a (b+2), g x = 0 := by
  have h : a ≤ b := by linarith
  have witness : ∀ f : ℝ → ℝ, Continuous f → (∫ x, band a b x * f x = 0) →
      ∃ x ∈ Ioo a (b+2), f x ≤ 0 := by
    intro f hf he
    by_contra! bad
    have hp : 0 < ∫ x, band a b x * f x := by
      apply integral_pos_of_integrable_nonneg_ne_zero (x := b)
        ((band_cont a b).mul hf) (band_int hf h)
      · intro x
        change 0 ≤ band a b x * f x
        by_cases hi : x ∈ Ioo a (b+2)
        · exact (mul_pos (band_pos ha hab hi) (bad x hi)).le
        · rw [band_off h hi,zero_mul]
      · have u : b ∈ Ioo a (b+2) := ⟨by linarith, by linarith⟩
        exact (mul_pos (band_pos ha hab u) (bad b u)).ne'
    linarith
  obtain ⟨x,hx,ex⟩ := witness g hg hz
  obtain ⟨y,hy,ey⟩ := witness (fun x => -g x) hg.neg (by
    simp only [mul_neg,integral_neg,hz,neg_zero])
  exact isPreconnected_Ioo.intermediate_value hx hy hg.continuousOn ⟨ex,neg_nonpos.mp ey⟩

def contrast (r s x : ℝ) := B x - B r/A r * A x - B s/C s * C x

theorem contrast_left {r s x : ℝ} (hr : r ∈ Ioo (2:ℝ) (4+2)) (hx : x ≤ 7) :
    (x ≤ r → contrast r s x ≤ 0) ∧ (r ≤ x → 0 ≤ contrast r s x) := by
  have hp : 0 < A r := band_pos (by norm_num) (by norm_num) hr
  have hc : C x = 0 := band_off (by norm_num : (8:ℝ) ≤ 10)
    (fun v => (not_lt.mpr (by linarith : x ≤ 8)) v.1)
  rw [contrast,hc,mul_zero,sub_zero,div_mul_eq_mul_div]
  have er : r ≤ 7 := by linarith [hr.2]
  exact ⟨fun h => sub_nonpos.mpr ((le_div_iff₀ hp).mpr (left_order h er)),
    fun h => sub_nonneg.mpr ((div_le_iff₀ hp).mpr (left_order h hx))⟩

theorem contrast_right {r s x : ℝ} (hs : s ∈ Ioo (8:ℝ) (10+2)) (hx : 7 ≤ x) :
    (x ≤ s → 0 ≤ contrast r s x) ∧ (s ≤ x → contrast r s x ≤ 0) := by
  have hp : 0 < C s := band_pos (by norm_num) (by norm_num) hs
  have ha : A x = 0 := band_off (by norm_num : (2:ℝ) ≤ 4)
    (fun v => (not_lt.mpr (by linarith : 4+2 ≤ x)) v.2)
  rw [contrast,ha,mul_zero,sub_zero,div_mul_eq_mul_div]
  have es : 7 ≤ s := by linarith [hs.1]
  constructor
  · intro h
    apply sub_nonneg.mpr
    apply (div_le_iff₀ hp).mpr
    linarith only [right_order h hx]
  · intro h
    apply sub_nonpos.mpr
    apply (le_div_iff₀ hp).mpr
    linarith only [right_order h es]

/-- Strictly convex differences have this oriented chord property.
The sign of the measured fourth-power difference is the sign of f. -/
def Bend (f : ℝ → ℝ) := ∀ x y z : ℝ, 2 < x → x < y → y < z → z < 12 →
  (z-x)*f y < (z-y)*f x + (y-x)*f z

def Tracks (g f : ℝ → ℝ) := ∀ x ∈ Ioo (2:ℝ) 12,
  (g x = 0 ↔ f x = 0) ∧ (f x < 0 → g x < 0) ∧ (0 < f x → 0 < g x)

theorem oriented {f g : ℝ → ℝ} {r s x : ℝ}
    (hr : r ∈ Ioo (2:ℝ) (4+2)) (hs : s ∈ Ioo (8:ℝ) (10+2))
    (fr : f r = 0) (fs : f s = 0) (hf : Bend f) (hg : Tracks g f)
    (hx : x ∈ Ioo (2:ℝ) 12) :
    (x < r → 0 < g x) ∧ (r < x → x < s → g x < 0) ∧ (s < x → 0 < g x) := by
  have sr : r < s := by linarith [hr.2,hs.1]
  have h12 : s < 12 := by linarith [hs.2]
  obtain ⟨_,neg,pos⟩ := hg x hx
  refine ⟨fun e => pos ?_, fun e l => neg ?_, fun e => pos ?_⟩
  · have h := hf x r s hx.1 e sr h12
    rw [fr,fs,mul_zero,mul_zero,add_zero] at h
    exact pos_of_mul_pos_right h (by linarith)
  · have h := hf r x s hr.1 e l h12
    rw [fr,fs,mul_zero,mul_zero,add_zero] at h
    exact neg_of_mul_neg_right h (by linarith)
  · have h := hf r s x hr.1 sr e hx.2
    rw [fr,fs,mul_zero,mul_zero,zero_add] at h
    exact pos_of_mul_pos_right h (by linarith)

/-- Matching the two outer bands determines the sign in the middle,
even though the bands overlap. -/
theorem middle_negative {f g : ℝ → ℝ} (hf : Bend f) (hg : Tracks g f) (gc : Continuous g)
    (ga : ∫ x, A x * g x = 0) (gz : ∫ x, C x * g x = 0) :
    ∫ x, B x * g x < 0 := by
  obtain ⟨r,hr,gr⟩ := band_root gc (by norm_num : (1:ℝ) < 2) (by norm_num : (2:ℝ)+2 ≤ 4) ga
  obtain ⟨s,hs,gs⟩ := band_root gc (by norm_num : (1:ℝ) < 8) (by norm_num : (8:ℝ)+2 ≤ 10) gz
  have fr := (hg r ⟨hr.1, by linarith [hr.2]⟩).1.mp gr
  have fs := (hg s ⟨by linarith [hs.1], by linarith [hs.2]⟩).1.mp gs
  have below : r < 7 := by linarith [hr.2]
  have above : 7 < s := by linarith [hs.1]
  have hsign : ∀ x, contrast r s x * g x ≤ 0 := by
    intro x
    by_cases hx : x ∈ Ioo (2:ℝ) 12
    · obtain ⟨p,q,u⟩ := oriented hr hs fr fs hf hg hx
      rcases le_total x 7 with h | h
      · obtain ⟨l,t⟩ := contrast_left (s := s) hr h
        rcases lt_trichotomy x r with e | e | e
        · exact mul_nonpos_of_nonpos_of_nonneg (l e.le) (p e).le
        · simp [e,gr]
        · exact mul_nonpos_of_nonneg_of_nonpos (t e.le) (q e (lt_of_le_of_lt h above)).le
      · obtain ⟨l,t⟩ := contrast_right (r := r) hs h
        rcases lt_trichotomy x s with e | e | e
        · exact mul_nonpos_of_nonneg_of_nonpos (l e.le) (q (lt_of_lt_of_le below h) e).le
        · simp [e,gs]
        · exact mul_nonpos_of_nonpos_of_nonneg (t e.le) (u e).le
    · have ax : A x = 0 := band_off (by norm_num : (2:ℝ) ≤ 4)
        (fun he => hx ⟨he.1, by linarith [he.2]⟩)
      have bx : B x = 0 := band_off (by norm_num : (4:ℝ) ≤ 8)
        (fun he => hx ⟨by linarith [he.1], by linarith [he.2]⟩)
      have cx : C x = 0 := band_off (by norm_num : (8:ℝ) ≤ 10)
        (fun he => hx ⟨by linarith [he.1], by linarith [he.2]⟩)
      simp [contrast,ax,bx,cx]
  have ai : Integrable (fun x => A x * g x) := band_int gc (by norm_num)
  have bi : Integrable (fun x => B x * g x) := band_int gc (by norm_num)
  have ci : Integrable (fun x => C x * g x) := band_int gc (by norm_num)
  let w := fun x => (B r/A r)*(A x*g x) + (B s/C s)*(C x*g x) - B x*g x
  have wi : Integrable w := ((ai.const_mul _).add (ci.const_mul _)).sub bi
  have wc : Continuous w := by
    have ac : Continuous A := band_cont 2 4
    have bc : Continuous B := band_cont 4 8
    have cc : Continuous C := band_cont 8 10
    unfold w
    fun_prop
  have hw (x : ℝ) : w x = -(contrast r s x * g x) := by unfold w contrast; ring
  have wn : 0 < ∫ x, w x := by
    apply integral_pos_of_integrable_nonneg_ne_zero (x := 7) wc wi
    · intro x
      exact (hw x).symm ▸ neg_nonneg.mpr (hsign x)
    · have ng := (oriented hr hs fr fs hf hg (show (7:ℝ) ∈ Ioo 2 12 by norm_num)).2.1 below above
      have cp : 0 < contrast r s 7 := by
        rw [contrast, show A 7 = 0 by norm_num [A,band,J],
          show C 7 = 0 by norm_num [C,band,J], mul_zero, mul_zero, sub_zero, sub_zero]
        exact band_pos (by norm_num) (by norm_num) (by norm_num)
      rw [hw]
      exact (neg_pos.mpr (mul_neg_of_pos_of_neg cp ng)).ne'
  unfold w at wn
  have ui : Integrable (fun x => B r/A r * (A x*g x) + B s/C s * (C x*g x)) :=
    (ai.const_mul _).add (ci.const_mul _)
  rw [integral_sub ui bi,
    integral_add (ai.const_mul _) (ci.const_mul _), integral_const_mul, integral_const_mul, ga, gz] at wn
  linarith

theorem clips_track {F Q : ℝ → ℝ} (pos : ∀ x ∈ Ioo (2:ℝ) 12, 0 < F x) :
    Tracks (fun x => F x ^ 4 - (max (Q x) 0) ^ 4) (fun x => F x - Q x) := by
  intro x h
  have fx := pos x h
  have less : F x - Q x < 0 → F x ^ 4 - (max (Q x) 0) ^ 4 < 0 := by
    intro l
    exact sub_neg.mpr (pow_lt_pow_left₀ (lt_max_of_lt_left (sub_neg.mp l)) fx.le (by decide))
  have more : 0 < F x - Q x → 0 < F x ^ 4 - (max (Q x) 0) ^ 4 := by
    intro l
    exact sub_pos.mpr (pow_lt_pow_left₀ (max_lt (sub_pos.mp l) fx) (le_max_right _ _) (by decide))
  refine ⟨⟨fun e => ?_,fun e => ?_⟩,less,more⟩
  · rcases lt_trichotomy (F x - Q x) 0 with l | l | l
    · exact ((less l).ne e).elim
    · exact l
    · exact ((more l).ne' e).elim
  · dsimp only at e ⊢
    rw [← sub_eq_zero.mp e, max_eq_left fx.le, sub_self]

theorem both_neg {g f : ℝ → ℝ} (h : Tracks g f) :
    Tracks (fun x => -g x) (fun x => -f x) := by
  intro x hx
  obtain ⟨he,hn,hp⟩ := h x hx
  simp only [neg_eq_zero, neg_lt_zero, neg_pos]
  exact ⟨he,hp,hn⟩

theorem remove_line {F : ℝ → ℝ} (b m : ℝ) (h : Bend F) :
    Bend (fun x => F x - (b + m*x)) := by
  intro x y z hx hy hz ht
  linarith only [h x y z hx hy hz ht]

theorem middle_positive {f g : ℝ → ℝ} (hf : Bend (fun x => -f x)) (hg : Tracks g f)
    (gc : Continuous g) (ga : ∫ x, A x * g x = 0) (gz : ∫ x, C x * g x = 0) :
    0 < ∫ x, B x * g x := by
  have e := middle_negative hf (both_neg hg) gc.neg
    (by simp only [mul_neg,integral_neg,ga,neg_zero])
    (by simp only [mul_neg,integral_neg,gz,neg_zero])
  simpa only [mul_neg,integral_neg,neg_lt_zero] using e

/-- On one old octave [r,2r], use density r⁻⁴. The ball primitive
accumulates the same mass on every octave. -/
theorem octave_ball {r : ℝ} (hr : 0 < r) :
    (∫ x in r..2*r, x^3 / r^4) = 15/4 := by
  rw [intervalIntegral.integral_div, integral_pow]
  push_cast
  field_simp
  ring

/-- A newly opened recording window sees a summable tail instead. -/
theorem octave_window {r : ℝ} (hr : 2 ≤ r) :
    (∫ x in r..2*r, (x^3 - (x-2)^3) / r^4) ≤ 14 / r := by
  have rp : 0 < r := by linarith
  calc
    _ ≤ ∫ x in r..2*r, (6 * x^2) / r^4 := by
      apply intervalIntegral.integral_mono_on (by linarith)
        (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _)
      intro x hx
      apply div_le_div_of_nonneg_right _ (by positivity)
      linarith [hx.1]
    _ = 14/r := by
      rw [intervalIntegral.integral_div, intervalIntegral.integral_const_mul, integral_pow]
      push_cast
      field_simp
      ring

theorem octave_tail (R : ℝ) (hR : 2 ≤ R) :
    Summable (fun n : ℕ => ∫ x in R*2^n..2*(R*2^n), (x^3 - (x-2)^3) / (R*2^n)^4) := by
  have rp : 0 < R := by linarith
  have major := (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).mul_left (14/R)
  apply Summable.of_nonneg_of_le _ _ major
  · intro n
    apply intervalIntegral.integral_nonneg (by linarith [show 0 < R*2^n by positivity])
    intro x hx
    exact div_nonneg (sub_nonneg.mpr (by nlinarith [sq_nonneg (x-1)])) (by positivity)
  · intro n
    have h : 2 ≤ R * 2^n := le_trans hR (le_mul_of_one_le_right rp.le (one_le_pow₀ (by norm_num)))
    apply (octave_window h).trans
    rw [div_pow,one_pow]
    exact le_of_eq (by ring)

theorem octave_infinite (R : ℝ) (hR : 2 ≤ R) :
    ¬ Summable (fun n : ℕ => ∫ x in R*2^n..2*(R*2^n), x^3 / (R*2^n)^4) := by
  have rp : 0 < R := by linarith
  have e (n : ℕ) : (∫ x in R*2^n..2*(R*2^n), x^3 / (R*2^n)^4) = 15/4 :=
    octave_ball (by positivity)
  simp only [e]
  intro h
  have fail := tendsto_nhds_unique (h.tendsto_atTop_zero) tendsto_const_nhds
  norm_num at fail

end
end ClockGateBands

#print axioms ClockGateBands.fresh
#print axioms ClockGateBands.old
#print axioms ClockGateBands.rising
#print axioms ClockGateBands.falling
#print axioms ClockGateBands.lo_mono
#print axioms ClockGateBands.hi_mono
#print axioms ClockGateBands.clip_mem
#print axioms ClockGateBands.clip_mono
#print axioms ClockGateBands.clip_left
#print axioms ClockGateBands.clip_mid
#print axioms ClockGateBands.clip_right
#print axioms ClockGateBands.join
#print axioms ClockGateBands.s_left
#print axioms ClockGateBands.s_right
#print axioms ClockGateBands.s_mono
#print axioms ClockGateBands.s_range
#print axioms ClockGateBands.shell_formula
#print axioms ClockGateBands.band_cont
#print axioms ClockGateBands.band_off
#print axioms ClockGateBands.s_interior
#print axioms ClockGateBands.s_pos
#print axioms ClockGateBands.s_lt
#print axioms ClockGateBands.band_pos
#print axioms ClockGateBands.left_order
#print axioms ClockGateBands.right_order
#print axioms ClockGateBands.band_int
#print axioms ClockGateBands.band_root
#print axioms ClockGateBands.contrast_left
#print axioms ClockGateBands.contrast_right
#print axioms ClockGateBands.oriented
#print axioms ClockGateBands.middle_negative
#print axioms ClockGateBands.clips_track
#print axioms ClockGateBands.both_neg
#print axioms ClockGateBands.remove_line
#print axioms ClockGateBands.middle_positive
#print axioms ClockGateBands.octave_ball
#print axioms ClockGateBands.octave_window
#print axioms ClockGateBands.octave_tail
#print axioms ClockGateBands.octave_infinite
