import Mathlib

/- Conditional comparison for CLOCK_RAY_FOUNDRY.md. The covariance entries,
   free-flight law and reduction to phase densities are analytical inputs. -/
namespace RayFoundry
open Finset Filter Topology
noncomputable section

variable {ι : Type} [Fintype ι]

def proj (g v : ι → ℝ) (i : ι) :=
  v i - g i * ((∑ j, g j * v j) / Fintype.card ι)

theorem remaining (g v : ι → ℝ) (hg : ∀ i, g i ^ 2 = 1) (hn : 0 < Fintype.card ι) :
    (∑ i, (proj g v i)^2) =
      (∑ i, (v i)^2) - (∑ i, g i*v i)^2/Fintype.card ι := by
  let d := (∑ i, g i*v i) / Fintype.card ι
  have step (i : ι) : (proj g v i)^2 = (v i)^2 - g i*v i*(2*d) + d^2 := by
    change (v i - g i*d)^2 = _
    linear_combination d^2 * hg i
  simp_rw [step]
  rw [sum_add_distrib, sum_sub_distrib, ← sum_mul, sum_const, card_univ, nsmul_eq_mul]
  have h : (Fintype.card ι : ℝ) ≠ 0 := by positivity
  unfold d
  field_simp
  ring

theorem independentSigns (g v : ι → ℝ) (hg : ∀ i, g i ^ 2 = 1) (i : ι) :
    proj g (fun j => g j * v j) i = g i * proj (fun _ => 1) v i := by
  unfold proj
  simp_rw [← mul_assoc, ← sq, hg, one_mul]
  ring

theorem quadratic [DecidableEq ι] (g : ι → ℝ) (hg : ∀ i, g i ^ 2 = 1) (a b : ℝ) :
    (∑ i, ∑ j, g i*g j*(a + if i=j then b-a else 0)) =
      a*(∑ i, g i)^2 + Fintype.card ι*(b-a) := by
  simp_rw [mul_add, mul_ite, mul_zero, sum_add_distrib]
  simp only [sum_ite_eq, mem_univ, ite_true, ← sq, hg, one_mul,
    sum_const, card_univ, nsmul_eq_mul, ← sum_mul, ← mul_sum]
  ring

theorem offDiag (u v : ℝ) (hu : 9/4 ≤ u) (hv : u ≤ 160*v) :
    9/(16*40) ≤ v := by linarith

def rebate (η a s : ℝ) := η/1000 * (1-(1+a*(s^2-40))/40)

theorem oneFlip (η a s : ℝ) :
    rebate η a (s-2) - rebate η a s = η*a*(s-1)/10000 := by
  unfold rebate
  ring

theorem density (x d : ℝ) (hx : |x| ≤ 4) (hd : 1/2 ≤ d) :
    (40/39)*(1+|x|/d) < 10 := by
  have h : |x|/d ≤ 8 := (div_le_iff₀ (by linarith : 0 < d)).mpr (by linarith)
  linarith

def gap : ℝ := 1/2500000
def ratio : ℝ := 1-3*gap

theorem netGap (η a s t l e f : ℝ) (hη : 1/2 ≤ η) (ha : 9/(16*40) ≤ a)
    (hs : s^2+4 ≤ t^2) (hl : 0 ≤ l ∧ l ≤ 1)
    (he : e ≤ 10/(8*4194304)) (hf : 0 ≤ f) :
    gap < (rebate η a s - (1-l)*e) - (rebate η a t - (1-l)*f) := by
  have hp : 9/1280 ≤ η*a := by nlinarith
  have hq := mul_le_mul_of_nonneg_left (show 4 ≤ t^2-s^2 by linarith)
    (show 0 ≤ η*a by linarith)
  have hw : (1-l)*e ≤ 10/(8*4194304) := by
    nlinarith [mul_le_mul_of_nonneg_left he (show 0 ≤ 1-l by linarith)]
  unfold gap rebate
  nlinarith [mul_nonneg (show 0 ≤ 1-l by linarith) hf]

theorem ratioStep (a b : ℝ) (ha : a+gap ≤ b) (hb : b ≤ 1/3) : a ≤ ratio*b := by
  unfold ratio gap at *
  linarith

-- Uniform pointwise advantage is preserved by the same positive copying map.
-- The two functions are masses or densities before normalization by total share.
theorem dominates {X : Type} (K : ℕ → (X → ℝ) → X → ℝ)
    (kp : ∀ i f g, (∀ x, f x ≤ g x) → ∀ x, K i f x ≤ K i g x)
    (kh : ∀ i f (r : ℝ), 0 ≤ r → ∀ x, K i (fun y => r*f y) x = r*K i f x)
    (A B F G : ℕ → X → ℝ)
    (h0 : ∀ x, A 0 x ≤ B 0 x) (hn : ∀ i x, 0 ≤ A i x)
    (hg : ∀ i x, 0 ≤ G i x) (hu : ∀ i x, G i x ≤ 1/3)
    (hd : ∀ i x, F i x + gap ≤ G i x)
    (a : ∀ i, A (i+1) = K i (fun y => A i y * F i y))
    (b : ∀ i, B (i+1) = K i (fun y => B i y * G i y)) :
    ∀ i x, A i x ≤ ratio^i * B i x := by
  have h : 0 ≤ ratio := by unfold ratio gap; norm_num
  intro i
  induction i with
  | zero => simpa using h0
  | succ i ih =>
    intro x
    rw [a i, b i, ← kh i _ _ (pow_nonneg h _) x]
    apply kp
    intro y
    calc
      A i y * F i y ≤ A i y * (ratio * G i y) :=
        mul_le_mul_of_nonneg_left (ratioStep _ _ (hd i y) (hu i y)) (hn i y)
      _ ≤ ratio^i * B i y * (ratio * G i y) :=
        mul_le_mul_of_nonneg_right (ih y) (mul_nonneg h (hg i y))
      _ = _ := by rw [pow_succ]; ring

theorem vanish : Tendsto (fun t : ℕ => ratio^t) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by unfold ratio gap; norm_num)
    (by unfold ratio gap; norm_num)

def stepBound (x y : ℝ) (r : ℕ) : Prop := x^r * y ≤ 1
def bigBound (y : ℝ) (t : ℕ) : Prop := 694 ≤ y^t

theorem block : stepBound ratio (253/250) 10000 := by
  unfold stepBound
  have h := one_add_mul_le_pow (show (-2:ℝ) ≤ 3*gap by unfold gap; norm_num) (10000 : ℕ)
  have step : ratio*(1+3*gap) ≤ 1 := by unfold ratio gap; norm_num
  have hr : 0 ≤ ratio := by unfold ratio gap; norm_num
  calc
    _ ≤ ratio^10000 * (1+3*gap)^10000 := by
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg hr _)
      convert h using 1
      unfold gap
      norm_num
    _ ≤ 1 := by
      rw [← mul_pow]
      exact pow_le_one₀ (mul_nonneg hr (by unfold gap; norm_num)) step

theorem large : bigBound (253/250) 550 := by
  unfold bigBound
  have h : (1347/1000:ℝ) ≤ (253/250)^25 := by norm_num
  rw [show (550:ℕ) = 25*22 by norm_num, pow_mul]
  exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h 22)

theorem oddsBound (a b : ℝ) (ha : 0 ≤ a) (hb : 694 ≤ b) (h : a*b ≤ 1) :
    7*a < 1/99 := by nlinarith

def within (a : ℝ) (r t : ℕ) : Prop := 7*a^(r*t) < 1/99

theorem blocks (a b : ℝ) (r t : ℕ) (hr : 0 ≤ a) (hb : 0 ≤ b)
    (h : stepBound a b r) (hbig : bigBound b t) : within a r t := by
  unfold stepBound at h
  unfold bigBound at hbig
  unfold within
  have hpow : (a^r*b)^t ≤ 1 := pow_le_one₀ (mul_nonneg (pow_nonneg hr _) hb) h
  rw [mul_pow] at hpow
  rw [pow_mul]
  exact oddsBound _ _ (pow_nonneg (pow_nonneg hr r) t) hbig hpow

theorem seedCount : 8 * 137846528820 ≥ (2:ℕ)^40 := by norm_num

theorem envelope (s m z c f r : ℝ) (hs : 0 ≤ s) (hm : s ≤ m)
    (hz : s ≤ z ∧ z ≤ 1) (hf : 0 < f ∧ f ≤ 1/3)
    (hr : 1-1/65536 ≤ r) (hc : m/256*((1-z)^2/2) ≤ c) :
    (1-1/65536)*(s*(1+3*(1-s)^2/512)) ≤ r*(z+c/f) := by
  have h1 : s*(1+3*(1-s)^2/512) ≤ z+3*s*(1-z)^2/512 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hz.1)
      (show 0 ≤ 512 - 3*s*(2-s-z) by nlinarith [mul_nonneg hs (sub_nonneg.mpr hz.1)])]
  have h2 : 3*s*(1-z)^2/512 ≤ c/f := by
    rw [le_div_iff₀ hf.1]
    nlinarith [mul_le_mul_of_nonneg_left hf.2 (show 0 ≤ s*(1-z)^2 by positivity),
      mul_le_mul_of_nonneg_right hm (sq_nonneg (1-z))]
  exact mul_le_mul hr (by linarith) (by positivity) (by linarith)

theorem margins {l : ℝ} (hl : 1/4 ≤ l ∧ l ≤ 27/100) :
    1/3000 < l*(9/64)*(9/50)-109/20000-1/2048 ∧
    1/3000 < (1-l)*(7/8)*(17/256)-l*(17/128)-109/20000-1/2048 := by
  constructor <;> linarith

end
end RayFoundry
