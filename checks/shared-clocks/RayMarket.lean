import Mathlib

/- Mechanical and barrier identities for CLOCK_RAY_MARKET.md.
   Critical point classification, calculus and asymptotics are written. -/
namespace RayMarket
noncomputable section

def D (m : ℝ) := 5/4 + m*(1-m)
def F (m : ℝ) := 1/2 - (3/8)/D m
def g (m : ℝ) := (3/8)*(1-2*m)/(D m)^2
def X (m : ℝ) := 1 - (2-m)/(2*D m)
def Y (m : ℝ) := 1 - (1+m)/(2*D m)

theorem det (m : ℝ) :
    (3/4+m)*(7/4-m) - (1/4)^2 = D m := by unfold D; ring

theorem positive (m : ℝ) (ha : 0 ≤ m) (hb : m ≤ 1) : 0 < D m := by
  unfold D
  nlinarith

theorem normal (m : ℝ) (h : 0 < D m) :
    (3/4+m)*X m-Y m/4 = m ∧ (7/4-m)*Y m-X m/4 = 1-m := by
  have u : D m = 5/4+m*(1-m) := rfl
  unfold X Y
  constructor <;> field_simp <;> rw [u] <;> ring

theorem value (m : ℝ) (h : 0 < D m) :
    1/2 - (m*X m+(1-m)*Y m)/2 = F m := by
  unfold X Y F
  field_simp
  unfold D
  ring

theorem marginal (m : ℝ) (h : 0 < D m) :
    ((1-X m)^2-(1-Y m)^2)/2 = g m := by
  unfold X Y g
  field_simp
  ring

theorem passive (x y m : ℝ) (ha : 0 ≤ m) (hb : m ≤ 1) :
    (x^2+y^2)/2 ≤ (3/4+m)*x^2 - x*y/2 + (7/4-m)*y^2 := by
  nlinarith [sq_nonneg (x-y),mul_nonneg ha (sq_nonneg x),
    mul_nonneg (sub_nonneg.mpr hb) (sq_nonneg y)]

theorem crossWeight (m a b : ℝ) (hm : 0 ≤ m) (hk : m ≤ 1)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ 1) :
    1/4 ≤ (7/4-m)*a*b + (a*(1-b)+(1-a)*b)/4 + (3/4+m)*(1-a)*(1-b) := by
  have h1 := mul_nonneg (show 0 ≤ 3/2-m by linarith) (mul_nonneg ha hb)
  have h2 := mul_nonneg (show 0 ≤ 1/2+m by linarith)
    (mul_nonneg (sub_nonneg.mpr ha') (sub_nonneg.mpr hb'))
  linarith

theorem collinear (a b x y z t : ℝ)
    (hx : x = a*x+b*z) (hy : y = a*y+b*t) (hb : 0 < b) :
    x*t-y*z = 0 := by
  have h : b*(x*t-y*z) = 0 := by linear_combination y*hx - x*hy
  exact (mul_eq_zero.mp h).resolve_left hb.ne'

theorem concavity (m : ℝ) (h : 0 < D m) :
    -(3/4)*(D m+(1-2*m)^2)/(D m)^3 < 0 := by
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) (by positivity))
    (by positivity)

theorem smallGroup (m cost : ℝ) (hm : 0 ≤ m) (hk : m ≤ 3/5)
    (hc : 1/25 ≤ cost) : 0 < g m+cost := by
  have h := positive m hm (by linarith)
  unfold g
  rw [add_comm, ← neg_lt_iff_pos_add',lt_div_iff₀ (by positivity : 0 < D m ^ 2)]
  have u : 5/4 ≤ D m := by unfold D; nlinarith
  have v : -(D m)^2*cost ≤ -(D m)^2/25 := by
    nlinarith [mul_le_mul_of_nonneg_left hc (sq_nonneg (D m))]
  by_cases ht : m ≤ 1/2
  · nlinarith
  · have r : 149/100 ≤ D m := by unfold D; nlinarith
    nlinarith

theorem bigGroup (m cost : ℝ) (hm : 4/5 ≤ m) (hk : m ≤ 1)
    (hc : cost ≤ 2/25) : g m+cost < 0 := by
  have h := positive m (by linarith) hk
  have r : D m ≤ 141/100 := by unfold D; nlinarith
  unfold g
  rw [← lt_neg_iff_add_neg,div_lt_iff₀ (by positivity : 0 < D m ^ 2)]
  nlinarith [mul_le_mul_of_nonneg_right hc (sq_nonneg (D m))]

theorem grid (k : ℕ) : (k:ℝ)/5 ≤ 3/5 ∨ 4/5 ≤ (k:ℝ)/5 := by
  rcases le_or_gt k 3 with h|h
  · have u : (k:ℝ) ≤ 3 := by exact_mod_cast h
    left; linarith
  · have e : 4 ≤ k := by omega
    have u : (4:ℝ) ≤ k := by exact_mod_cast e
    right; linarith

theorem feeFloor (a b c d e : ℝ)
    (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1) (he : 0 ≤ e)
    (hm : a+b+c+d+e = 7/2) :
    37/1000 ≤ (4*a+5*b+6*c+7*d+8*e)/500 := by linarith

theorem margin :
    F (4/5) + 4402/100000 + 2/1000 < F (7/10) + 37/1000 ∧
    F (1/5) + 1598/100000 + 2/1000 < F (7/10) + 37/1000 := by
  norm_num [F,D]

theorem endpoint :
    X 1 = 3/5 ∧ Y 1 = 1/5 ∧ F 1 + 3/50 = 13/50 ∧ F 0 = 1/5 := by
  norm_num [X,Y,F,D]

theorem dissipation (x y a : ℝ) : x*(-a-(x-y))+y*(x-y)+a*x = -(x-y)^2 := by ring

theorem portKernel (a b u : ℝ) : a+(u-a-b)+b = u := by ring

theorem reflectFee (a b c d e : ℝ) :
    (4*a+5*b+6*c+7*d+8*e)/100-(4*e+5*d+6*c+7*b+8*a)/100 =
    -(a-e)/25-(b-d)/50 := by ring

theorem acceleration (a b c d e w : ℝ) (ha : e < a) (hb : d < b)
    (hw : 0 < w) (hw' : w < 1) :
    0 < -4*w*(1-w)/5*((4*a+5*b+6*c+7*d+8*e)/100-
    (4*e+5*d+6*c+7*b+8*a)/100) := by
  rw [reflectFee]
  have h : 0 < 4*w*(1-w)/5 := by
    have hh := sub_pos.mpr hw'
    positivity
  have f : 0 < (a-e)/25+(b-d)/50 := by linarith
  linarith [mul_pos h f]

theorem response (m b : ℝ) (hm : 0 < D m) (ha : 0 ≤ m) (hk : m ≤ 1) (hb : 0 < b) :
    0 < ((7/4-m)*b + (-b)/4)/D m ∧ (b/4+(3/4+m)*(-b))/D m < 0 := by
  constructor
  · exact div_pos (by nlinarith) hm
  · exact div_neg_of_neg_of_pos (by nlinarith) hm

end
end RayMarket
