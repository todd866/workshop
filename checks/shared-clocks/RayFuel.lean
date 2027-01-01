import Mathlib

/-! Algebraic checks for CLOCK_RAY_FUEL.md. The reduction from oscillator
histories to accepted power, and the finite counting proof, are in the note. -/
namespace RayFuel
noncomputable section
open Real

theorem splitter (x y u v : ℝ) :
    ((x+u)/2)^2 + ((y+v)/2)^2 + ((x-u)/2)^2 + ((y-v)/2)^2 =
      (x^2+y^2+u^2+v^2)/2 := by ring

theorem mean_phase (a b : ℝ) :
    (cos a+cos b)/2 = cos ((a-b)/2)*cos ((a+b)/2) := by
  rw [Real.cos_add_cos]
  ring

theorem bright_power (a b : ℝ) :
    ((cos a+cos b)/2)^2 + ((sin a+sin b)/2)^2 = (1+cos (a-b))/2 := by
  rw [Real.cos_sub]
  linear_combination (1/4)*Real.sin_sq_add_cos_sq a + (1/4)*Real.sin_sq_add_cos_sq b

theorem projection (x y a : ℝ) :
    (x*cos a + y*sin a)^2 ≤ x^2+y^2 := by
  have h : (x*cos a + y*sin a)^2+(x*sin a-y*cos a)^2 = x^2+y^2 := by
    linear_combination (x^2+y^2)*Real.sin_sq_add_cos_sq a
  linarith [sq_nonneg (x*sin a-y*cos a)]

theorem split_error (p q d : ℝ) (h : p-q=d) (w : 16*p+q=0) :
    p=d/17 ∧ q= -16*d/17 := by constructor <;> linarith

theorem inward (s δ : ℝ) (hs : 19/100 ≤ s) (hd : |δ| ≤ 1/10) :
    9/100 ≤ s-δ := by linarith [le_abs_self δ]

theorem peak (d e : ℝ) (hd : |d| ≤ 2/5) (he : |e| ≤ 1/5) :
    93/100 ≤ cos (d/2)*cos (e/2-15*d/34) := by
  have h1 : |d/2| ≤ 1/5 := by rw [abs_le] at *; constructor <;> linarith
  have h2 : |e/2-15*d/34| ≤ 3/10 := by
    rw [abs_le] at hd he ⊢
    constructor <;> linarith
  have c1 : 98/100 ≤ cos (d/2) := by
    have hs := sq_le_sq.mpr (h1.trans (le_abs_self _))
    nlinarith [@Real.one_sub_sq_div_two_le_cos (d/2)]
  have c2 : 191/200 ≤ cos (e/2-15*d/34) := by
    have hs := sq_le_sq.mpr (h2.trans (le_abs_self _))
    nlinarith [@Real.one_sub_sq_div_two_le_cos (e/2-15*d/34)]
  nlinarith [mul_nonneg (sub_nonneg.mpr c1) (sub_nonneg.mpr c2)]

theorem delayed (a b power : ℝ) (ha : 93/100 ≤ a) (hb : 93/100 ≤ b)
    (hp : ((a+b)/2)^2 ≤ power) : 86/100 ≤ power := by
  nlinarith [sq_nonneg ((a+b)/2-93/100)]

theorem dark (d : ℝ) (hd : |d| ≤ 2/5) : sin (d/2)^2 ≤ 1/25 := by
  have h : |sin (d/2)| ≤ 1/5 := by
    apply Real.abs_sin_le_abs.trans
    rw [abs_le] at hd ⊢
    constructor <;> linarith
  have hh := sq_le_sq.mpr (h.trans (le_abs_self _))
  norm_num at hh
  linarith

theorem beat (x y f : ℝ) (hf : 1/16384 ≤ |f|) :
    |(sin x - sin y)/(2*f)| ≤ 16384 := by
  rw [abs_div, abs_mul, abs_of_pos (show (0:ℝ)<2 by norm_num)]
  apply (div_le_iff₀ (by linarith : 0 < 2*|f|)).mpr
  linarith [abs_sub (sin x) (sin y), Real.abs_sin_le_one x, Real.abs_sin_le_one y]

def price : ℝ := 64*32^2+2048

theorem wins (W : ℝ) (h : (81920-7)*(86/100) ≤ W) : price < W := by
  unfold price; linarith

theorem misses (W : ℝ) (h : W ≤ 81920/2+16384 ∨ W ≤ 7+81920/25 ∨ W ≤ 1/2) :
    W < price := by
  unfold price; rcases h with h|h|h <;> linarith

theorem recovers_first (t : ℝ) (h : price ≤ t) : 6 < t := by
  unfold price at h; linarith

theorem pulse_budget : (price-2048)/64 = 32^2 := by norm_num [price]

theorem delayed_integral (now old corr : ℝ) (h : corr^2 ≤ now*old)
    (hn : 0 ≤ now) (ho : 0 ≤ old) :
    (now+old-2*corr)/4 ≤ (now+old)/2 := by
  by_contra! hbad
  nlinarith [sq_nonneg (now-old),
    mul_neg_of_neg_of_pos (show now+old+2*corr < 0 by linarith)
      (show 0 < now+old-2*corr by linarith)]

theorem affine_iff {G E : Type*} [AddCommGroup G] [AddCommGroup E] (b : G → E) :
    (∀ x y u v, x+y=u+v → b x + b y = b u + b v) ↔
    (∀ x y, b (x+y) - b 0 = (b x - b 0) + (b y - b 0)) := by
  constructor
  · intro h x y
    have a := h x y (x+y) 0 (by simp)
    rw [show b (x+y) = b x + b y - b 0 from eq_sub_of_add_eq a.symm]
    abel
  · intro h x y u v he
    have a := h x y
    rw [he, h u v] at a
    calc
      _ = (b x-b 0 + (b y-b 0)) + (b 0+b 0) := by abel
      _ = _ := by rw [← a]; abel

theorem toggle (bad incident : ℤ) :
    (bad-incident)+(35-incident) = bad+(35-2*incident) := by ring

theorem plane_counts : 35 - 1 - 3*6 = (16:ℕ) ∧
    4*16 = (64:ℕ) ∧ 64*3 = (12:ℕ)*16 ∧ 64+35-2*16 = (67:ℕ) := by decide

theorem plane_escape :
    (140:ℕ)-64 = 76 ∧ 140-67 = (73:ℕ) ∧ 140-56 = (84:ℕ) ∧
    140-35 = (105:ℕ) := by decide

theorem rarity : (1820*16 : ℕ)^2 = 757120 * (35*4*4*2) := by norm_num

end
end RayFuel
