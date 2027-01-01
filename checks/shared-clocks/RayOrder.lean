import Mathlib

/- Conditional scalar bounds for a series of n gates, CLOCK_RAY_ORDER.md. -/
namespace RayOrder

theorem ratios (n : ℕ) (hn : 4 ≤ n) :
    (2/3:ℝ)^n ≤ 1/5 ∧ (1/6:ℝ)^n ≤ (2/3:ℝ)^n/256 := by
  have h := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 2/3) (by norm_num : (2/3:ℝ) ≤ 1) hn
  have g := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num : (1/4:ℝ) ≤ 1) hn
  constructor
  · linarith
  · rw [show (1/6:ℝ) = (2/3)*(1/4) by norm_num, mul_pow]
    nlinarith [mul_le_mul_of_nonneg_left g (show 0 ≤ (2/3:ℝ)^n by positivity)]

theorem rangeBound {a b u v : ℝ} (ha : a ≤ 1/5) (hb : 0 ≤ b) (hb' : b ≤ a/256)
    (hu : |u| ≤ 1) (hv : |v| ≤ 1) :
    1/2 ≤ 1+2*a*u+2*b*v ∧ 1+2*a*u+2*b*v ≤ 3/2 := by
  have h : 0 ≤ a := by linarith
  obtain ⟨l,r⟩ := abs_le.mp hu
  obtain ⟨s,t⟩ := abs_le.mp hv
  constructor <;> nlinarith

theorem slopes {a b m t x : ℝ} (hb : 0 ≤ b) (hb' : b ≤ a/256)
    (ht : |t| ≤ m) (hx : |x| ≤ 2) :
    3/2*a*m ≤ 2*a*m + 4*b*t*x ∧ 2*a*m + 4*b*t*x ≤ 5/2*a*m := by
  have hm := (abs_nonneg t).trans ht
  have he : |t*x| ≤ m*2 := by rw [abs_mul]; exact mul_le_mul ht hx (abs_nonneg _) hm
  obtain ⟨l,r⟩ := abs_le.mp he
  constructor <;> nlinarith [mul_le_mul_of_nonneg_right hb' hm,
    mul_le_mul_of_nonneg_left l hb, mul_le_mul_of_nonneg_left r hb]

theorem selection {a m c f : ℝ} (ha : 0 ≤ a) (hm : 0 ≤ m)
    (hf : 1/2 ≤ f ∧ f ≤ 3/2)
    (hc : 3/2*a*m*((1-m)^2/2) ≤ c ∧ c ≤ 5/2*a*m) :
    m*(1+a*(1-m)^2/2) ≤ m+c/f ∧ m+c/f ≤ m*(1+5*a) := by
  have hp : 0 < f := by linarith
  rw [add_comm m (c/f), ← sub_le_iff_le_add, le_div_iff₀ hp, ← le_sub_iff_add_le, div_le_iff₀ hp]
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left hf.2
    (show 0 ≤ a*m*(1-m)^2 by positivity), mul_le_mul_of_nonneg_left hf.1 (show 0 ≤ a*m by positivity)]

theorem coarse {a r m y d : ℝ} (ha : 0 ≤ a) (hm : 0 ≤ m)
    (hr : 0 ≤ r) (hl : r ≤ 1-d/2) (hd : 12*a ≤ d) (hy : y ≤ m*(1+5*a)) :
    r*y ≤ m*(1-d/12) := by
  apply (mul_le_mul_of_nonneg_left hy hr).trans
  have h : r*(1+5*a) ≤ 1-d/12 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h hm]

theorem fine {a r m y d : ℝ} (ha : 0 < a) (hu : a ≤ 1/5) (hm : 0 ≤ m)
    (hr : 1-4*d ≤ r) (hd : 64*d ≤ a) (hy : m*(1+a*(1-m)^2/2) ≤ y) :
    (m ≤ 1/2 → m*(1+a/20) ≤ r*y) ∧ (1/2 ≤ m → 1/2 ≤ r*y) := by
  have h : 1-a/16 ≤ r := by linarith
  have j := mul_le_mul h hy (by positivity) (by linarith : 0 ≤ r)
  constructor
  · intro e
    have i : 1/4 ≤ (1-m)^2 := by nlinarith [sq_nonneg (m-1/2)]
    have k : (1+a/20) ≤ (1-a/16)*(1+a/8) := by nlinarith
    have l := mul_le_mul_of_nonneg_left i (show 0 ≤ (1-a/16)*m*a by
      have : 0 ≤ 1-a/16 := by linarith
      positivity)
    nlinarith only [j,l,mul_le_mul_of_nonneg_left k hm]
  · intro e
    have i : 0 ≤ 1-a/16 := by linarith
    have k : 0 ≤ m-1/2 := by linarith
    have b : 0 ≤ 1-a/16-1/2 := by linarith
    have l : m*(1-m)^2 ≥ 1/8-(m-1/2)/2 := by
      nlinarith [mul_nonneg k (sq_nonneg (1-m)),sq_nonneg (m-1/2)]
    have p := mul_le_mul_of_nonneg_left l (show 0 ≤ (1-a/16)*a by positivity)
    have g : 0 ≤ (1-a/16)*(1-a/4) := by
      have : 0 ≤ 1-a/4 := by linarith
      positivity
    nlinarith only [j,p,mul_nonneg g k,show 0 ≤ a*(1-a/8) by nlinarith]

theorem equivalent {a m : ℝ} (hm : 0 < m) :
    64*(1/m^2) ≤ a ↔ 64 ≤ m^2*a := by
  rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < m^2)]
  ring_nf

end RayOrder
