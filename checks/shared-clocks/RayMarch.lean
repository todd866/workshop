import Mathlib

/- Algebraic and finite propagation steps for CLOCK_RAY_MARCH.md.
   Continuous dynamics and their connection to these hypotheses are written. -/
namespace RayMarch

noncomputable def spring (x y : ℝ) := 1/2 - (x+y)^2/8
noncomputable def force (c x l r : ℝ) := c*(2*x+l+r)/4

theorem slider (x y u : ℝ) :
    ((u-x)^2+(1-x^2)+(u-y)^2+(1-y^2))/4 =
    spring x y + (u-(x+y)/2)^2/2 := by
  unfold spring
  ring

theorem wave (v f : ℝ) : v*(f-2*v) - v*f = -(2*v^2) := by ring

theorem mirror (c x l : ℝ) : force c x l (-x) = c*(x+l)/4 := by
  unfold force
  ring

theorem tie (x : ℝ) : force 1 0 x (-x) = 0 := by
  unfold force
  ring

theorem cone {b c x l r : ℝ}
    (hc : 0 ≤ c) (hb : c ≤ b) (h : 0 ≤ 2*x+l+r) (hu : 2*x+l+r ≤ 4) :
    0 ≤ force c x l r ∧ force c x l r ≤ b := by
  unfold force
  constructor
  · exact div_nonneg (mul_nonneg hc h) (by norm_num)
  · nlinarith [mul_le_mul_of_nonneg_left hu hc]

theorem drive {c x l r : ℝ} (hc : 4/5 ≤ c) (h : 1/2 ≤ 2*x+l+r) :
    1/10 ≤ force c x l r := by
  unfold force
  nlinarith [mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr h)]

theorem crossing {e a : ℝ} (he : 0 ≤ e) (ha : (12-(1-e)/2)/20 ≤ a) :
    Real.pi/6 < a := by
  linarith [Real.pi_lt_d2]

/-- For each distance layer, a predecessor suffices in the preceding round
    of the upper bound. The hypotheses carry the dynamical content. -/
theorem spread {ι : Type} (dist : ι → ℕ) (near : ι → ι → Prop)
    (hit : ι → ℕ → Prop) (init : ∀ i, dist i = 0 → hit i 0)
    (path : ∀ i, dist i ≠ 0 → ∃ j, near i j ∧ dist j + 1 = dist i)
    (step : ∀ i j t, near i j → hit j t → hit i (t+1)) :
    ∀ i, hit i (dist i) := by
  suffices h : ∀ n : ℕ, ∀ i, dist i = n → hit i n from fun i => h (dist i) i rfl
  intro n
  induction n with
  | zero => exact init
  | succ n ih =>
    intro i hi
    obtain ⟨j, hj, hd⟩ := path i (by omega)
    exact step i j n hj (ih j (by omega))

theorem envelope {a l r b : ℝ} (ha : a ≤ b) (hl : l ≤ 2*b) (hr : r ≤ 2*b) :
    a + (2*a+l+r)/4 - b ≤ 3*b/2 := by linarith

theorem lineWork {x c v l r : ℝ} (hc : 0 ≤ c) (hv : 0 ≤ v)
    (h : 0 ≤ l+r) :
    (x*c*v)/2 ≤ force c x l r * v := by
  unfold force
  linarith [mul_nonneg (mul_nonneg hc h) hv]

theorem boundaries :
    spring 1 1 = 0 ∧ spring 1 (-1) = 1/2 ∧
    spring 1 0 + spring 0 (-1) = 3/4 := by norm_num [spring]

theorem seed (x : ℝ) : spring x 0 + spring 0 x = 1 - x^2/4 := by
  unfold spring
  ring

theorem boundaryPrice (w t : ℝ) (hw : 0 ≤ w) (ht : 0 ≤ t) (h : w+t = 2) :
    1 ≤ w/2 + 3*t/4 ∧ w/2 + 3*t/4 ≤ 3/2 := by constructor <;> linarith

theorem variation (x y a b : ℝ) :
    spring (x-a) (y-b) - spring x y =
    (x+y)*(a+b)/4 - (a+b)^2/8 := by unfold spring; ring

theorem squareBound (a b : ℝ) : (a+b)^2/8 ≤ (a^2+b^2)/4 := by
  nlinarith [sq_nonneg (a-b)]

theorem supported {d k : ℝ} (hd : 0 < d) (hu : d < 1) (hk : 2 ≤ k) :
    0 < k*d/4 - d^2/2 := by
  nlinarith [mul_le_mul_of_nonneg_right hk hd.le]

theorem isolated {d : ℝ} (h : 0 < d) :
    2 * spring (1-d) (-1) < 2 * spring 1 (-1) := by
  unfold spring
  nlinarith [sq_pos_of_pos h]

theorem interior (l x r d : ℝ) :
    spring l (x+d) + spring (x+d) r + (spring l (x-d) + spring (x-d) r) =
    2*(spring l x + spring x r) - d^2/2 := by unfold spring; ring

theorem diagonal {x c l r : ℝ} (hx : x^2+c^2=1)
    (hl : -1 ≤ l) (hu : l ≤ 1) (hr : -1 ≤ r) (hw : r ≤ 1) :
    0 ≤ 1 + (2*c^2-x*(2*x+l+r))/4 := by
  have hl2 : l^2 ≤ 1 := by nlinarith
  have hr2 : r^2 ≤ 1 := by nlinarith
  have hx2 : x^2 ≤ 1 := by nlinarith
  nlinarith [sq_nonneg (x-l), sq_nonneg (x-r), sq_nonneg c]

theorem rowBound {x c l b : ℝ} (h : x^2+c^2=1) (g : l^2+b^2=1) :
    c*b - x*l ≤ 1 := by
  nlinarith [sq_nonneg (c-b), sq_nonneg (x+l)]

theorem neighbor {a b : ℝ} (ha : 1/6 ≤ a) (hb : 1/6 ≤ b) :
    1/144 ≤ a*b/4 := by
  nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)]

theorem amplify {a c x l r : ℝ} (ha : 0 ≤ a) (hc : 4/5 ≤ c)
    (hx : 4*a/5 ≤ x) (h : 0 ≤ l+r) : a/4 ≤ force c x l r := by
  unfold force
  have hp : 8*a/5 ≤ 2*x+l+r := by linarith
  nlinarith [mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr hp)]

theorem lowerTime {δ A T : ℝ} (hd : 0 < δ) (ha : 0 < A)
    (hit : A ≤ δ*Real.exp T) : Real.log (A/δ) ≤ T := by
  apply (Real.log_le_iff_le_exp (div_pos ha hd)).mpr
  exact (div_le_iff₀ hd).mpr (by linarith)

theorem upperTime {δ A T c u : ℝ} (hd : 0 < δ) (ha : 0 < A)
    (hc : 0 < c) (hu : 0 < u) (hit : c*δ*Real.exp (u*(T-1))/2 ≤ A) :
    T ≤ 1 + Real.log (2*A/(c*δ))/u := by
  have hp := mul_pos hc hd
  have h : u*(T-1) ≤ Real.log (2*A/(c*δ)) := by
    apply (Real.le_log_iff_exp_le (by positivity : 0 < 2*A/(c*δ))).mpr
    exact (le_div_iff₀ hp).mpr (by linarith)
  have hh : T-1 ≤ Real.log (2*A/(c*δ))/u := (le_div_iff₀ hu).mpr (by linarith)
  linarith

end RayMarch
