import Mathlib

/- Scalar certificates for the two-chain switch. The spectral and
   weak-damping arguments are in CLOCK_RAY_MERGE.md. -/
namespace RayMerge
noncomputable section

def bA : ℝ := 21/121
def bB : ℝ := 11/36
def fee : ℝ := 1/50
def U : ℝ := 929/1050
def g : ℝ := (56/81)/8
def W (a b x v w : ℝ) : ℝ :=
  g * ((a*v - b*w)^2 + (241/45)*(a-b)^2*x^2)

theorem funds : bA * (1-U) = fee ∧ fee < bB * (1-U) ∧ bA < bB := by
  norm_num [bA,bB,U,fee]

theorem noInjection (x : ℝ) :
    ((11/10 + 6/5)*x^2 - (1/2 + 1/2)*x^2)/2 = 13/20*x^2 := by ring

theorem split (x y : ℝ) :
    (1/2)*(x^2+y^2) + 13/20*(x-y)^2 =
      (1/2)*(x+y)^2/2 + (9/5)*(x-y)^2/2 := by ring

theorem overlaps (z : ℝ) (hz : 0 ≤ z) (hs : z^2 = 56/81) :
    5/3 ≤ z*(99/49) ∧ z*(99/49) ≤ 17/10 ∧
    3/2 ≤ z*(54/29) ∧ z*(54/29) ≤ 8/5 := by
  have lo : 83/100 ≤ z := by nlinarith
  have hi : z ≤ 84/100 := by nlinarith
  constructor
  · linarith
  constructor
  · linarith
  constructor
  · linarith
  · linarith

theorem speedBounds (x v w u : ℝ) (hu : u ≤ U)
    (hv : v^2 + (551/110)*x^2 = 2*u*bA)
    (hw : w^2 + (151/30)*x^2 = 2*u*bB) :
    |v| < 56/100 ∧ |w| < 74/100 ∧ |x| < 26/100 := by
  unfold bA at hv
  unfold bB at hw
  unfold U at hu
  refine ⟨?_,?_,?_⟩
  · nlinarith [sq_nonneg x, sq_abs v, abs_nonneg v]
  · nlinarith [sq_nonneg x, sq_abs w, abs_nonneg w]
  · nlinarith [sq_nonneg v, sq_abs x, abs_nonneg x]

theorem orient (v w : ℝ) (hv : |v| ≤ 56/100) (hw : |w| ≤ 74/100)
    (h : 63/50 ≤ |v-w|) :
    (52/100 ≤ v ∧ w ≤ -70/100) ∨ (v ≤ -52/100 ∧ 70/100 ≤ w) := by
  rw [abs_le] at hv hw
  rcases le_abs.mp h with h | h
  · left; constructor <;> linarith
  · right; constructor <;> linarith

theorem reflect (a b x v w : ℝ) : W a b x (-v) (-w) = W a b x v w := by
  unfold W
  ring

theorem profit (a b x v w c : ℝ) (ha : 5/3 ≤ a) (hb : 3/2 ≤ b)
    (hv : 52/100 ≤ v) (hw : w ≤ -70/100) (hc : c ≤ bB) :
    27/1000 < W a b x v w - U*c - fee := by
  have hv' : (5/3)*(52/100) ≤ a*v := mul_le_mul ha hv (by norm_num) (by linarith)
  have hw' : (3/2)*(70/100) ≤ b*(-w) := mul_le_mul hb (by linarith) (by norm_num) (by linarith)
  have h : 23/12 ≤ a*v - b*w := by linarith
  have h2 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 23/12) h 2
  unfold bB at hc
  unfold W g U fee
  linarith [mul_nonneg (sq_nonneg (a-b)) (sq_nonneg x)]

theorem parallelLoss (a b x v w : ℝ) (ha : 5/3 ≤ a) (ha' : a ≤ 17/10)
    (hb : 3/2 ≤ b) (hb' : b ≤ 8/5) (hx : |x| ≤ 26/100)
    (hv : 52/100 ≤ v) (hv' : v ≤ 56/100)
    (hw : 70/100 ≤ w) (hw' : w ≤ 74/100) :
    W a b x v w < 11/1000 := by
  have h : |a*v-b*w| ≤ 32/100 := by
    rw [abs_le]
    constructor
    · linarith [mul_le_mul ha hv (by norm_num) (by linarith),
        mul_le_mul hb' hw' (by linarith) (by norm_num)]
    · linarith [mul_le_mul ha' hv' (by linarith) (by norm_num),
        mul_le_mul hb hw (by norm_num) (by linarith)]
  have hd : |a-b| ≤ 1/5 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hh := pow_le_pow_left₀ (abs_nonneg _) h 2
  have hp := pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (mul_le_mul hd hx (abs_nonneg _) (by norm_num)) 2
  rw [sq_abs] at hh
  rw [mul_pow, sq_abs, sq_abs] at hp
  unfold W g
  linarith

def penalty (a b : ℝ) : ℝ :=
  a^2*(551/110) + b^2*(151/30) - (241/45)*(a-b)^2

theorem curvature (a b : ℝ) (ha : 5/3 ≤ a) (ha' : a ≤ 17/10)
    (hb : 3/2 ≤ b) (hb' : b ≤ 8/5) : 24 < penalty a b := by
  have hd : |a-b| ≤ 1/5 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hh := pow_le_pow_left₀ (abs_nonneg _) hd 2
  rw [sq_abs] at hh
  unfold penalty
  linarith [pow_le_pow_left₀ (by norm_num) ha 2, pow_le_pow_left₀ (by norm_num) hb 2]

theorem oracle (a b x v w p q : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hp : p^2 = v^2 + (551/110)*x^2) (hq : q^2 = w^2 + (151/30)*x^2)
    (hc : -(v*w) ≤ p*q) :
    W a b x v w + g * penalty a b * x^2 ≤ g * (a*p+b*q)^2 := by
  have h := mul_le_mul_of_nonneg_left hc (mul_nonneg ha hb)
  unfold W penalty g
  linarith only [h, congrArg (fun z => a^2*z) hp, congrArg (fun z => b^2*z) hq]

theorem waitCost (u R c : ℝ) (hu : u ≤ U) (h : c ≤ R) :
    u*R - u*c - fee ≤ U*(R-c) - fee := by
  linarith [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr h)]

theorem population (p gain cost : ℝ) (h : 0 < gain) :
    0 < p*gain - cost ↔ cost/gain < p := by
  rw [div_lt_iff₀ h, sub_pos]

end
end RayMerge
