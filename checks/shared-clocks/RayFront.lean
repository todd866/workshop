import Mathlib

/-! Scalar checks for CLOCK_RAY_FRONT.md. The differential equation,
spectral estimates and weak-load convergence are written arguments. -/
namespace RayFront
noncomputable section

theorem attach (g x y : ℝ) (h : x = y) : g*(x-y)^2/2=0 := by rw [h]; ring

theorem eigenstep (x t r : ℝ) (h : r*(x-7/10-t/10) = 1/10) :
    7/10*r + (1+r*t)/10 = x*r := by linarith

def step (x t : ℝ) := 1/(10*x-7-t)
def tip (x : ℝ) := 1/(10*x-6)

theorem tip_bounds (x : ℝ) (l : 11/10 ≤ x) (u : x ≤ 14/10) :
    1/8 ≤ tip x ∧ tip x ≤ 1/3 := by
  have h : 0 < 10*x-6 := by linarith
  unfold tip
  rw [le_div_iff₀ h, div_le_iff₀ h]
  constructor <;> linarith

theorem step_bounds (x t : ℝ) (l : 11/10 ≤ x) (u : x ≤ 14/10)
    (a : 0 ≤ t) (b : t ≤ 1/3) :
    1/8 ≤ step x t ∧ step x t ≤ 1/3 := by
  have h : 0 < 10*x-7-t := by linarith
  unfold step
  rw [le_div_iff₀ h, div_le_iff₀ h]
  constructor <;> linarith

theorem step_diff (x t z : ℝ) (l : 11/10 ≤ x) (b : t ≤ 1/3) (c : z ≤ 1/3) :
    step x t-step x z = step x t*step x z*(t-z) := by
  have ht : 0 < 10*x-7-t := by linarith
  have hz : 0 < 10*x-7-z := by linarith
  unfold step
  field_simp
  ring

theorem contraction (x t z : ℝ) (l : 11/10 ≤ x) (u : x ≤ 14/10)
    (a : 0 ≤ t) (b : t ≤ 1/3) (c : 0 ≤ z) (d : z ≤ 1/3) :
    |step x t-step x z| ≤ |t-z|/9 := by
  obtain ⟨e,f⟩ := step_bounds x t l u a b
  obtain ⟨i,j⟩ := step_bounds x z l u c d
  rw [step_diff x t z l b d, abs_mul, abs_mul,
    abs_of_nonneg (by linarith : 0 ≤ step x t), abs_of_nonneg (by linarith : 0 ≤ step x z)]
  have h : step x t*step x z ≤ 1/9 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right h (abs_nonneg (t-z))]

theorem radial_overlap (x y : ℝ) (hx : 1 < x) (hy : 1 < y) :
    HasSum (fun k : ℕ => ((-1/x)^k)*((-1/y)^k)) (1-1/(x*y))⁻¹ := by
  have p : 0 < x*y := mul_pos (by linarith) (by linarith)
  have h : 1/(x*y) < 1 := by
    rw [div_lt_iff₀ p]
    nlinarith
  simp_rw [← mul_pow, div_mul_div_comm, neg_mul_neg, one_mul]
  exact hasSum_geometric_of_lt_one (by positivity) h

theorem damped_correction (e b v a k h w z : ℝ)
    (hz : k*z-h*z=w) :
    e*w*v-e*((-h*v-e*b*a)*z+k*z*v) = e^2*b*z*a := by
  rw [← hz]
  ring

def after (E c f T : ℝ) := T*(E-c/f)

theorem extra_cost (E c f T : ℝ) (hc : 0 < c) (hf : 0 < f) (hu : f ≤ 1)
    (ht : 0 < T) (hl : T ≤ 1) (ok : c < f*E) :
    0 < after E c f T ∧ after E c f T ≤ E-c := by
  have p : 0 < E-c/f := sub_pos.mpr (by rw [div_lt_iff₀ hf]; nlinarith)
  have n : c ≤ c/f := (le_div_iff₀ hf).mpr (by nlinarith)
  unfold after
  exact ⟨mul_pos ht p, by nlinarith [mul_le_mul_of_nonneg_right hl p.le]⟩

-- Scale out the accumulated projection loss T_0 ... T_{k-1}.
theorem debit (E c f T P : ℝ) (hp : 0 < P) (ht : 0 < T) (hf : 0 < f) :
    after E c f T/(P*T) = E/P - c/(f*P) := by
  unfold after
  field_simp

theorem transfer (E c f P : ℝ) (hp : 0 < P) (hf : 0 < f) :
    c < f*E ↔ c/(f*P) < E/P := by
  rw [div_lt_div_iff₀ (by positivity) hp]
  rw [show E*(f*P) = f*E*P by ring]
  exact (mul_lt_mul_iff_left₀ hp).symm

theorem telescope (X fee : ℕ → ℝ) (n : ℕ)
    (h : ∀ k < n, X (k+1) = X k - fee k) :
    X n = X 0 - ∑ k ∈ Finset.range n, fee k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [h n (by omega), ih (fun k hk => h k (by omega)), Finset.sum_range_succ]
    ring

def seed (v : ℝ) := 21/121 * ((3-v)^2/20)

theorem strength : seed (-2) = 25*seed 2 := by norm_num [seed]

theorem first_link : 1/1000 < 9/10*seed 2 ∧ 1/1000 < 9/10*seed (-2) := by
  norm_num [seed]

theorem second_link (T f : ℝ) (a : 86/100 < T) (b : T < 88/100)
    (l : 24/1000 < f) (u : f < 25/1000) :
    f*after (seed 2) (1/1000) (9/10) T < 1/1000 ∧
      1/1000 < f*after (seed (-2)) (1/1000) (9/10) T := by
  have p : 2/100 < f*T := by nlinarith
  have q : f*T < 23/1000 := by nlinarith
  unfold after seed
  constructor <;> nlinarith

theorem third_stop (E f : ℝ) (h : E ≤ seed (-2)) (l : 0 ≤ f) (u : f ≤ 1/1000) :
    f*E < 1/1000 := by
  unfold seed at h
  nlinarith [mul_le_mul_of_nonneg_left h l]

theorem pooled_loss (E c f T : ℝ) (hf : 0 < f) (ok : c < f*E)
    (ht : T < 1) : c/f + after E c f T < E := by
  have p : 0 < E-c/f := sub_pos.mpr (by rw [div_lt_iff₀ hf]; nlinarith)
  unfold after
  nlinarith [mul_pos (sub_pos.mpr ht) p]

theorem break_even (benefit E c f T : ℝ) :
    E < benefit + (c/f - c) + after E c f T ↔
    c+(1-T)*(E-c/f) < benefit := by
  unfold after
  constructor <;> intro h <;> linarith

end
end RayFront
