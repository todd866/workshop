import Mathlib

/- Mechanical and accounting steps for CLOCK_RAY_DOCK.md. The continuous
   ensemble and Fourier integration are described in the note. -/
namespace RayDock

noncomputable def mode (a b c : ℝ) := a-2*b+c
noncomputable def kick (a b c r : ℝ) := (mode a b c-r)/6
noncomputable def energy (a b c r : ℝ) := (a^2+b^2+c^2)/2 + r^2/12

theorem swap (a b c r : ℝ) :
    let k := kick a b c r
    mode (a-k) (b+2*k) (c-k) = r := by
  simp only [kick, mode]
  ring

theorem elastic (a b c r : ℝ) :
    let k := kick a b c r
    energy (a-k) (b+2*k) (c-k) (mode a b c) = energy a b c r := by
  simp only [energy, kick, mode]
  ring

theorem reverse (a b c r : ℝ) :
    let k := kick a b c r
    let l := kick (a-k) (b+2*k) (c-k) (mode a b c)
    (a-k-l, b+2*k+2*l, c-k-l) = (a,b,c) := by
  simp only [kick, mode, Prod.mk.injEq]
  constructor
  · ring
  constructor <;> ring

theorem preserved (a b c k : ℝ) :
    a-k+(b+2*k)+(c-k) = a+b+c ∧ (c-k)-(a-k)=c-a := by
  constructor <;> ring

theorem arrival {g u : ℝ} (h : 0 < u) (hg : 0 ≤ g) (hl : g < 2*Real.pi) :
    0 ≤ g/u ∧ g/u < 2*Real.pi/u ∧ u*(g/u)=g := by
  exact ⟨div_nonneg hg h.le, (div_lt_div_iff_of_pos_right h).mpr hl,
    by field_simp⟩

theorem hidden (x g u t : ℝ) (h : u ≠ 0) :
    x+g+u*(t-g/u)=x+u*t := by field_simp; ring

theorem incidence {a b c : ℝ} (ha : 1 ≤ a ∧ a ≤ 2)
    (hb : 2 ≤ b ∧ b ≤ 3) (hc : 6 ≤ c ∧ c ≤ 7) :
    1 ≤ mode a b c ∧ mode a b c ≤ 5 ∧
    1/3 ≤ a-kick a b c 0 ∧ 2*(a-kick a b c 0) ≤ b+2*kick a b c 0 := by
  unfold kick mode
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

theorem support (a b c : ℝ) :
    57*(a^2+b^2+c^2)-(2*a+2*b+7*c)^2 =
      (2*b-2*a)^2+(2*c-7*a)^2+(2*c-7*b)^2 := by ring

theorem debit {a b c : ℝ} (ha : 1 ≤ a ∧ a ≤ 2)
    (hb : 2 ≤ b ∧ b ≤ 3) (hc : 6 ≤ c ∧ c ≤ 7) :
    (mode a b c)^2/(4800*(a^2+b^2+c^2)) ≤ 1/10944 := by
  have h₁ := (incidence ha hb hc).1
  have h₂ : 57*mode a b c ≤ 5*(2*a+2*b+7*c) := by unfold mode; linarith
  have h₃ := pow_le_pow_left₀ (show 0 ≤ 57*mode a b c by linarith) h₂ 2
  have hp : 0 < 4800*(a^2+b^2+c^2) := by nlinarith [sq_nonneg b, sq_nonneg c]
  rw [div_le_iff₀ hp]
  linarith [support a b c, sq_nonneg (2*b-2*a), sq_nonneg (2*c-7*a),
    sq_nonneg (2*c-7*b)]

theorem latency {u m g : ℝ} (h : 0 < u) (hm : 1 ≤ m)
    (hg : 0 ≤ g) (hl : g < 2*Real.pi) :
    g/(u*m) < 2*Real.pi/u := by
  have hp : u ≤ u*m := by nlinarith
  exact (div_le_div_of_nonneg_left hg h hp).trans_lt
    ((div_lt_div_iff_of_pos_right h).mpr hl)

theorem delayCost {g u : ℝ} (h : 0 < u) :
    (g/u)^2*(u^2/12)=g^2/12 := by field_simp

theorem paired {a b x y : ℝ} (ha : 0 < a) (hx : 0 < x)
    (hb : 2*a ≤ b) (hy : 2*x ≤ y) : 1 ≤ ((b+y)-(a+x))/(a+x) := by
  rw [le_div_iff₀ (by linarith : 0 < a+x)]
  linarith

theorem winding {a b q : ℝ} (hb : 0 < b) (hs : 1 ≤ a+b) (hq : 1 ≤ q) :
    3*(a+b) ≤ Real.pi*(a+b*q) := by
  have h : a+b ≤ a+b*q := by nlinarith
  nlinarith [Real.pi_gt_three]

theorem envelope {x y : ℝ} (h : 0 < x) (hy : x ≤ y) :
    (Real.sin y / y)^2 ≤ 1/x^2 := by
  rw [div_pow]
  have hp : 0 < y := h.trans_le hy
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have he : Real.sin y ^ 2 ≤ 1 := by
    nlinarith [Real.sin_sq_add_cos_sq y, sq_nonneg (Real.cos y)]
  calc
    _ ≤ 1*x^2 := mul_le_mul_of_nonneg_right he (sq_nonneg _)
    _ ≤ _ := by nlinarith

theorem angleLoss (d : ℝ) : 1-Real.cos d ≤ d^2/2 := by
  have h : |Real.sin (d/2)| ≤ |d/2| := Real.abs_sin_le_abs
  have hh := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs, sq_abs] at hh
  have he : Real.cos d = 1-2*Real.sin (d/2)^2 := by
    linarith [Real.cos_two_mul (d/2), Real.sin_sq_add_cos_sq (d/2),
      show Real.cos (2*(d/2)) = Real.cos d by ring_nf]
  linarith

noncomputable def use (x : ℝ) := x-x^2/2
noncomputable def serial (d : ℝ) := (216+32*Real.cos d)/4096

theorem serialLoss (d : ℝ) :
    (use (248/4096)-use (serial d))/5 ≤ d^2/1280 := by
  have h : 0 ≤ serial d := by unfold serial; linarith [Real.neg_one_le_cos d]
  have l : serial d ≤ 248/4096 := by unfold serial; linarith [Real.cos_le_one d]
  have g := pow_le_pow_left₀ h l 2
  have hl : 248/4096-serial d ≤ d^2/256 := by unfold serial; linarith [angleLoss d]
  unfold use
  linarith

noncomputable def cap : ℝ := 29406492809689/27624826994688000
noncomputable def best : ℝ := 919359/2621440
noncomputable def free : ℝ := 183099/524288

theorem combine :
    (744060214027/429719531028480:ℝ)/10 +
    (83839/29491200+196326293/208089907200+377003/130056192)*2/15 = cap := by
  unfold cap
  norm_num

theorem net {x y r d : ℝ} (hx : x ≤ 1/10944) (hy : y ≤ 1/10944)
    (hr : best - cap - d^2/1280 ≤ r) (hd : |d| ≤ 1/2) :
    free + 1/32000 < r-x-y := by
  have h := pow_le_pow_left₀ (abs_nonneg _) hd 2
  rw [sq_abs] at h
  unfold best cap at hr
  unfold free
  linarith

theorem matched {x y r : ℝ} (hx : x ≤ 1/10944) (hy : y ≤ 1/10944)
    (hr : best-cap ≤ r) : free + 1/4500 < r-x-y := by
  unfold best cap at hr
  unfold free
  linarith

theorem signal : (32*4096:ℕ)-56*28*56-4*(28*1*28)=40128 := by norm_num

noncomputable def fit (c b d m h z : ℝ) := c+b*m*z-d*h*(2*z^2-1)

theorem growth {c b d m h z w : ℝ} (hb : 43264 ≤ b)
    (hd : 0 ≤ d ∧ d ≤ 784) (hh : |h| ≤ m)
    (hz : |z| ≤ 1) (hw : |w| ≤ 1) (ho : w ≤ z) :
    40128*m*(z-w) ≤ fit c b d m h z - fit c b d m h w := by
  have hm : 0 ≤ m := (abs_nonneg _).trans hh
  have h₁ : h*(z+w) ≤ m*2 := by
    apply le_trans (le_abs_self _)
    rw [abs_mul]
    exact mul_le_mul hh (by linarith [abs_add_le z w]) (abs_nonneg _) hm
  have h₂ : 40128*m ≤ b*m-2*d*(h*(z+w)) := by
    linarith [mul_le_mul_of_nonneg_left h₁ hd.1,
      mul_le_mul_of_nonneg_right hb hm, mul_le_mul_of_nonneg_right hd.2 hm]
  unfold fit
  linarith [mul_le_mul_of_nonneg_right h₂ (sub_nonneg.mpr ho)]

theorem shrink {f g gap : ℝ} (hg : 0 < g) (hu : g ≤ 41943040)
    (hd : 0 ≤ gap) (hf : f+gap ≤ g) :
    f/g ≤ 1-gap/41943040 := by
  rw [div_le_iff₀ hg]
  linarith [mul_le_mul_of_nonneg_left hu hd]

theorem mismatched (u r : ℝ) (h : 0 < r) :
    ((1-r)/(1+r)*u)^2 + r*(2*u/(1+r))^2 = u^2 := by
  have hd : 1+r ≠ 0 := by linarith
  field_simp
  ring

theorem exactStop {u r : ℝ} (hu : u ≠ 0) (hr : 0 < r) :
    (1-r)/(1+r)*u = 0 ↔ r=1 := by
  rw [mul_eq_zero, div_eq_zero_iff]
  have h : 1+r ≠ 0 := by linarith
  simp only [h, hu, or_false, sub_eq_zero]
  exact eq_comm

end RayDock
