import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Basic.Real.Basic

/-! KIT_CHOICE.md. No partner label enters the local readout.
The links to the event process and to invasion are in the note. -/
namespace KitChoice
noncomputable section

theorem same_probe {p q : ℝ} (h : (1+1/2+1)*p = 1/2+q) (g : 2*q = p) :
    p = 1/4 := by linarith

theorem mixed_probe {p q : ℝ} (h : (1+1/4+3/2)*p = 1/4+3/2*q) (g : 3*q = 2*p) :
    p = 1/7 := by linarith

def alpha : ℝ := (3/4)^5
def beta : ℝ := (6/7)^5
def A (v : ℝ) := 1-alpha*(1-v)
def B (v : ℝ) := 1-beta*(1-v)

theorem endpoint : A 0 = 781/1024 ∧ B 0 = 9031/16807 := by
  norm_num [A,B,alpha,beta]

theorem control_order {k : ℝ} (hl : 73/100 < k) (hh : k < 74/100) :
    B 0 < k ∧ k < A 0 := by
  rw [endpoint.1,endpoint.2]
  constructor <;> linarith

/-- h_r is the average retention probability on histories with r returns. -/
def avg (x h0 h1 h2 h3 h4 h5 : ℝ) :=
  (x^5*h0 + 5*x^4*h1 + 10*x^3*h2 + 10*x^2*h3 + 5*x*h4 + h5)/(1+x)^5

theorem support (h0 h1 h2 h3 h4 h5 : ℝ) (e0 : 0 ≤ h0)
    (e1 : h1 ≤ 1) (e2 : h2 ≤ 1) (e3 : h3 ≤ 1) (e4 : h4 ≤ 1) (e5 : h5 ≤ 1) :
    5*beta*(avg 3 h0 h1 h2 h3 h4 h5 - A 0) ≤
    2*A 0*(8*A 0-5)*(avg 6 h0 h1 h2 h3 h4 h5 - B 0) := by
  norm_num [avg,A,B,alpha,beta]
  linarith

theorem tangent {a b u v : ℝ} (ha : 0 < a) (hu : 5/8 < u) (hv : v < 1)
    (h : 5*(1-v)*(a-u) ≤ 2*u*(8*u-5)*(b-v)) :
    2*((1-b)/(1-v)) + ((1-5/(8*a))/(1-5/(8*u))) ≤ 3 := by
  have hh : 0 < 8*u-5 := by linarith
  have hp : 0 < u := by linarith
  have hd : 0 < 1-v := by linarith
  have ht : (1-5/(8*a))/(1-5/(8*u)) = (8*a-5)*u/(a*(8*u-5)) := by
    field_simp
  rw [ht]
  field_simp
  apply (mul_le_mul_iff_right₀ hp).mp
  nlinarith only [mul_le_mul_of_nonneg_left h ha.le,
    mul_nonneg hd.le (sq_nonneg (a-u))]

theorem product_bound {x y : ℝ} (hx : 0 ≤ x) (h : 2*x+y ≤ 3) :
    x^2*y ≤ 1 := by
  nlinarith only [mul_le_mul_of_nonneg_left h (sq_nonneg x),
    mul_nonneg (sq_nonneg (x-1)) (show 0 ≤ 2*x+1 by positivity)]

theorem gain_bound {a b u v : ℝ} (ha : 0 < a) (hb : b ≤ 1)
    (hu : 5/8 < u) (hv : v < 1)
    (h : 5*(1-v)*(a-u) ≤ 2*u*(8*u-5)*(b-v)) :
    (1-b)^2*(1-5/(8*a)) ≤ (1-v)^2*(1-5/(8*u)) := by
  have hd : 0 < 1-v := by linarith
  have hp : 0 < 1-5/(8*u) := sub_pos.mpr ((div_lt_one (by linarith : 0 < 8*u)).mpr (by linarith))
  have t := product_bound (div_nonneg (sub_nonneg.mpr hb) hd.le) (tangent ha hu hv h)
  rw [div_pow, div_mul_div_comm, div_le_iff₀ (by positivity), one_mul] at t
  exact t

theorem five_optimal (h0 h1 h2 h3 h4 h5 : ℝ) (e0 : 0 ≤ h0)
    (e1 : h1 ≤ 1) (e2 : h2 ≤ 1) (e3 : h3 ≤ 1) (e4 : h4 ≤ 1) (e5 : h5 ≤ 1)
    (ha : 5/8 < avg 3 h0 h1 h2 h3 h4 h5) (hb : avg 6 h0 h1 h2 h3 h4 h5 ≤ 1) :
    (1-avg 6 h0 h1 h2 h3 h4 h5)^2*(1-5/(8*avg 3 h0 h1 h2 h3 h4 h5)) ≤
    (1-B 0)^2*(1-5/(8*A 0)) := by
  apply gain_bound (by linarith) hb (by rw [endpoint.1]; norm_num) (by rw [endpoint.2]; norm_num)
  simpa [B] using support h0 h1 h2 h3 h4 h5 e0 e1 e2 e3 e4 e5

/-- Column sums are 224 and 110. D measures the change in the first row
applied to the resident vector (q,1). -/
theorem determinant {l r q w D : ℝ}
    (h : 224*q+110=w*(q+1)) (hd : l*q+r-w*q = D) :
    (w-l)*(w-(110-r))-r*(224-l) = -(224-w)*D := by
  rw [← hd]
  linear_combination (l-w) * h

theorem sign_test {a b w q p da db : ℝ}
    (he : p*(w-110*b) = (1-p)*q*(w-224*a)) :
    (w-110*b)*(112*(1-p)*q*da-110*p*db) =
    (1-p)*q*(112*(w-110*b)*da-110*(w-224*a)*db) := by
  linear_combination -110*db * he

theorem blind_gradient {w k : ℝ} (hw : 0 < w) (hk : 0 ≤ k) :
    0 < 112*(w-110*k)-110*(w-224*k) := by linarith

theorem conditional_gradient {w v : ℝ} (hw : w ≤ 224) (hv : 0 ≤ v) :
    0 < 112*(w-110*B v)*alpha-110*(w-224*A v)*beta := by
  norm_num [A,B,alpha,beta]
  linarith

theorem direction {w v t : ℝ} (hw : w ≤ 224) (hv : 0 ≤ v) (ht : v < t) :
    0 < 112*(w-110*B v)*(A t-A v)-110*(w-224*A v)*(B t-B v) := by
  have hh := mul_pos (sub_pos.mpr ht) (conditional_gradient hw hv)
  unfold A B at *
  linarith only [hh]

/-- Write s,t for the probabilities of seeing no return with J,P.
A longer window retains more often in both types of pair. -/
theorem longer_gradient {w s t : ℝ} (hw : w ≤ 224) (hs : 0 < s)
    (ht : t ≤ 1) (hst : 112*s ≤ 110*t) :
    0 < 112*(w-110*(1-t))*s-110*(w-224*(1-s))*t := by
  nlinarith only [mul_nonneg (sub_nonneg.mpr hw) (sub_nonneg.mpr hst),
    mul_nonneg hs.le (sub_nonneg.mpr ht), hs]

theorem longer_wins {w s t f g : ℝ} (hw : w ≤ 224) (hs : 0 < s)
    (ht : 0 < t) (ht' : t ≤ 1) (hst : 112*s ≤ 110*t)
    (hpos : 224*(1-s) < w) (hf : f ≤ g) (hg : g < 1) :
    0 < 112*(w-110*(1-t))*(s*(1-f))-110*(w-224*(1-s))*(t*(1-g)) := by
  have h₁ := mul_pos (longer_gradient hw hs ht' hst) (by linarith : 0 < 1-f)
  have h₂ := mul_nonneg (mul_pos (sub_pos.mpr hpos) ht).le (sub_nonneg.mpr hf)
  linarith only [h₁,h₂]

theorem growth_barrier {x s : ℝ} (hx : 0 ≤ x) (hxs : x ≤ 1/10) (hs : 0 ≤ s) (hi : s ≤ 1) :
    (140+84*x+55/2*s+1)*x ≤
      224*A 0*x + ((1-A 0)*224*x+(1-B 0)*55*s)^2/224 := by
  rw [endpoint.1,endpoint.2]
  by_cases h : s ≤ 3/4
  · nlinarith [mul_nonneg hx (sub_nonneg.mpr h),
      mul_nonneg hx (sub_nonneg.mpr hxs),
      sq_nonneg ((1-(781:ℝ)/1024)*224*x+(1-9031/16807)*55*s)]
  · nlinarith [mul_nonneg hx (sub_nonneg.mpr hi), mul_nonneg hx (sub_nonneg.mpr hxs),
      mul_nonneg hs hx, sq_nonneg x, mul_nonneg (sub_nonneg.mpr (le_of_not_ge h)) hs]

end
end KitChoice
