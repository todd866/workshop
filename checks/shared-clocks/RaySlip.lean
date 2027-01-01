import Mathlib

/- See CLOCK_RAY_SLIP.md for the port model, quadrature, population
   assembly and limits. Time averages are inputs to the algebra. -/
namespace RaySlip
noncomputable section

def fast (q : ℝ) := 1 + q/3
def slow (q : ℝ) := 1 - q/5
def pF (q : ℝ) := (fast q)^2/2
def pS (q : ℝ) := 3*(slow q)^2/2

theorem port (a b g : ℝ) : g*(a^2-b^2) = (a+b)*(g*(a-b)) := by ring

theorem reverse (a b g : ℝ) :
    (-b)+(-a) = -(a+b) ∧ g*((-b)-(-a)) = g*(a-b) := by
  constructor <;> ring

theorem balance (x s : ℝ) (q : ℝ) (h : q = 1-x*s) :
    2-3/2*fast q-x*s/2 = 0 ∧ 2-5/2*slow q+x*s/2 = 0 := by
  subst q
  unfold fast slow
  constructor <;> ring

theorem motion (q : ℝ) :
    fast q - slow q = 8/15*q ∧ (3*fast q+5*slow q)/8 = 1 := by
  unfold fast slow
  constructor <;> ring

theorem conserved (q : ℝ) :
    pF q + pS q + (fast q-1)^2 + (slow q-1)^2 +
    (1-q)/2*(fast q-slow q) = 2 := by
  unfold pF pS fast slow
  ring

theorem potential_derivative (x : ℝ) (a : ℝ → ℝ) (t : ℝ)
    (h : HasDerivAt a (8/15*(1-x*Real.sin (a t))) t) :
    HasDerivAt (fun s => x/2*(1-Real.cos (a s)))
      (x/2*Real.sin (a t)*(8/15*(1-x*Real.sin (a t)))) t := by
  convert ((hasDerivAt_const t (1 : ℝ)).sub h.cos).const_mul (x/2) using 1
  ring

theorem moment_derivative (x : ℝ) (a : ℝ → ℝ) (t q : ℝ)
    (hq : q = 1-x*Real.sin (a t)) (h : HasDerivAt a (8/15*q) t) :
    HasDerivAt (fun s => 15*x/8 * Real.cos (a s)) (q^2-q) t := by
  convert h.cos.const_mul (15*x/8) using 1
  rw [hq]
  ring

theorem load_expansion (q : ℝ) :
    pF q = 1/2+7/18*q+(q^2-q)/18 ∧
    pS q = 3/2-27/50*q+3*(q^2-q)/50 := by
  unfold pF fast pS slow
  constructor <;> ring

def loss (x c d : ℝ) := 7/18*d + c*x
def gain (d : ℝ) := 27/50*d
def f0 : ℝ := 8/9
def s0 : ℝ := 24/25

theorem mean_load (r c x : ℝ) :
    1/2+7/18*r-c*x = f0-loss x c (1-r) ∧
    3/2-27/50*r = s0+gain (1-r) := by
  unfold f0 loss s0 gain
  constructor <;> ring

def mixed (p a : ℝ) := (1-a)*p*(1-p)
def both (p a : ℝ) := p-mixed p a
def neither (p a : ℝ) := 1-p-mixed p a

theorem pair_weights (p a : ℝ) (hp : p ∈ Set.Icc (0:ℝ) 1) (ha : a ∈ Set.Icc (0:ℝ) 1) :
    0 ≤ both p a ∧ 0 ≤ mixed p a ∧ 0 ≤ neither p a ∧
    both p a + 2*mixed p a + neither p a = 1 := by
  obtain ⟨p0,p1⟩ := hp
  obtain ⟨a0,a1⟩ := ha
  have u : 0 ≤ 1-p := by linarith
  have v : 0 ≤ 1-a := by linarith
  unfold both neither mixed
  refine ⟨?_, by positivity, ?_, by ring⟩
  · nlinarith [mul_nonneg a0 (mul_nonneg p0 u), sq_nonneg p]
  · nlinarith [mul_nonneg a0 (mul_nonneg p0 u), sq_nonneg (1-p)]

def total (p a L G : ℝ) :=
  (both p a + mixed p a)*(f0-L+s0+G) + (mixed p a + neither p a)*(f0+s0)

def carriers (p a L G : ℝ) :=
  both p a*(f0-L+s0+G) + mixed p a*(f0-L) + mixed p a*s0

theorem pair_sum (p a L G : ℝ) : total p a L G = f0+s0+p*(G-L) := by
  unfold total both neither
  ring

theorem reproduction (p a L G : ℝ) :
    carriers p a L G - p*total p a L G = p*(1-p)*(a*G-L) := by
  unfold total carriers both neither mixed
  ring

theorem growth (p a L G : ℝ) (hp : 0 < p) (hp' : p < 1)
    (h : 0 < total p a L G) : p < carriers p a L G / total p a L G ↔ L < a*G := by
  rw [lt_div_iff₀ h, ← sub_pos, reproduction, mul_pos_iff_of_pos_left
    (mul_pos hp (sub_pos.mpr hp')), sub_pos]

def withinPair (p a L G : ℝ) :=
  mixed p a*((f0-L)-(s0+G))/4 + mixed p a*(s0-f0)/4
def betweenPair (p a L G : ℝ) :=
  both p a*(1-p)*(f0-L+s0+G)/2 +
  mixed p a*(1/2-p)*(f0-L+s0+G)/2 +
  mixed p a*(1/2-p)*(f0+s0)/2 + neither p a*(0-p)*(f0+s0)/2

theorem price (p a L G : ℝ) :
    withinPair p a L G = -p*(1-p)*(1-a)*(L+G)/4 ∧
    betweenPair p a L G = p*(1-p)*(1+a)*(G-L)/4 ∧
    withinPair p a L G + betweenPair p a L G =
    (carriers p a L G - p*total p a L G)/2 := by
  rw [reproduction]
  unfold withinPair betweenPair both neither mixed
  refine ⟨?_, ?_, ?_⟩ <;> ring

def benefit (a : ℝ) := 27/50*a-7/18
def score (x c d a : ℝ) := a*gain d-loss x c d

theorem score_formula (x c d a : ℝ) : score x c d a = benefit a*d-c*x := by
  unfold score benefit gain loss
  ring

theorem slip_identity (x r : ℝ) (h : x^2+r^2=1) (hr : 0 ≤ r) :
    1-r = x*(x/(1+r)) := by
  have h1 : 0 < 1+r := by linarith
  rw [← mul_div_assoc, eq_div_iff h1.ne']
  nlinarith

theorem slip_fraction (x r : ℝ) (hx : 0 < x) (hx' : x < 1)
    (h : x^2+r^2=1) (hr : 0 ≤ r) : 0 < 1-r ∧ 1-r < x := by
  rw [slip_identity x r h hr]
  have u : x/(1+r) < 1 := (div_lt_one (by linarith : 0 < 1+r)).mpr (by linarith)
  exact ⟨by positivity, mul_lt_of_lt_one_right hx u⟩

theorem slipping_loses (x c d a : ℝ) (hc : 0 < c) (hx : x < 1)
    (hd : 0 < d) (hd' : d < x) :
    score x c d a < max 0 (score 1 c 1 a) := by
  rw [score_formula, score_formula]
  by_cases h : 0 ≤ benefit a
  · have h' : benefit a*d-c*x ≤ x*(benefit a-c) := by
      nlinarith [mul_le_mul_of_nonneg_left hd'.le h]
    by_cases b : 0 < benefit a-c
    · apply lt_of_lt_of_le _ (le_max_right _ _)
      nlinarith [mul_lt_mul_of_pos_right hx b]
    · apply lt_of_lt_of_le _ (le_max_left _ _)
      nlinarith [mul_lt_mul_of_pos_right hd' hc, mul_le_mul_of_nonneg_right (le_of_not_gt b) hd.le]
  · apply lt_of_lt_of_le _ (le_max_left _ _)
    nlinarith [mul_neg_of_neg_of_pos (lt_of_not_ge h) hd, mul_pos hc (lt_trans hd hd')]

theorem excess_capacity (x c a : ℝ) (hc : 0 < c) (hx : 1 < x) :
    score x c 1 a < score 1 c 1 a := by
  rw [score_formula, score_formula]
  nlinarith

theorem capture_iff (a c : ℝ) :
    0 < score 1 c 1 a ↔ (7/18+c)*50/27 < a := by
  rw [score_formula]
  unfold benefit
  constructor <;> intro h <;> linarith

theorem barrier (x r c a : ℝ) (h : x^2+r^2 = 1) (hr : 0 ≤ r) (hx : 0 < x) :
    0 < score x c (1-r) a ↔ c < benefit a*(x/(1+r)) := by
  rw [score_formula, slip_identity x r h hr]
  have eq : benefit a*(x*(x/(1+r)))-c*x = x*(benefit a*(x/(1+r))-c) := by ring
  rw [eq, mul_pos_iff_of_pos_left hx, sub_pos]

theorem width_order (y z : ℝ) (hy : 0 ≤ y) (hz : z ≤ 1) (hyz : y < z) :
    2*y/(1+y^2) < 2*z/(1+z^2) := by
  rw [div_lt_div_iff₀ (by positivity : 0 < 1+y^2) (by positivity : 0 < 1+z^2)]
  have h : 0 < 1-y*z := by nlinarith [mul_le_mul_of_nonneg_left hz hy]
  nlinarith [mul_pos (sub_pos.mpr hyz) h]

theorem example_threshold (a : ℝ) :
    0 < score 1 (1/10) 1 a ↔ 220/243 < a := by
  rw [capture_iff]
  norm_num

theorem example_gap :
    gain 1 - loss 1 (1/10) 1 = 23/450 ∧
    2*((1/10)/benefit 1)/(1+((1/10)/benefit 1)^2) = 6120/6649 := by
  norm_num [gain, loss, benefit]

theorem many_rates (F S a meanG L G : ℝ) :
    (F-L + (a*(S+G)+(1-a)*(S+meanG)))/2 =
    (F+S+(1-a)*meanG)/2 + (a*G-L)/2 := by ring

theorem odds_growth (b z u v : ℝ) (h : 0 < b+v) (hp : 0 < z) :
    z < z*((b+u)/(b+v)) ↔ v < u := by
  rw [lt_mul_iff_one_lt_right hp, one_lt_div h]
  exact add_lt_add_iff_left b

theorem read_torque (q r : ℝ) (hq : -1 ≤ q) (hr : -1 ≤ r)
    (he : pF q = pF r) : q = r := by
  unfold pF fast at he
  have ht : (q-r)*(6+q+r)=0 := by nlinarith
  have hu : 0 < 6+q+r := by linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp ht).resolve_right hu.ne')

theorem angle_record (a b : ℝ) : fast a < fast b ↔ a < b := by
  unfold fast
  constructor <;> intro h <;> linarith

theorem error_budget (t f s : ℝ) (hf : |f| ≤ t) (hs : |s| ≤ t)
    (a : ℝ) (ha : |a| ≤ 1) : |f+a*s| ≤ 2*t := by
  have h : |a*s| ≤ t := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg s) ha).trans hs
  linarith [abs_add_le f (a*s)]

/-- Concavity of the circular arc between two points. -/
theorem arc (u v a b t s : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) (hs : 0 ≤ s)
    (h : u^2+a^2 = v^2+b^2) (hm : (t*u+(1-t)*v)^2+s^2 = u^2+a^2) :
    t*a+(1-t)*b ≤ s := by
  have e : s^2-(t*a+(1-t)*b)^2 = t*(1-t)*((u-v)^2+(a-b)^2) := by
    linear_combination hm + (1-t)*h
  have q : 0 ≤ 1-t := by linarith
  have z : 0 ≤ t*(1-t)*((u-v)^2+(a-b)^2) := by positivity
  nlinarith

def twoLow (p : ℝ) := benefit 1*((1-p)+p*(25/16)*(1-3/5))-1/10
def twoHigh (p : ℝ) := benefit 1*((1-p)+p*(25/16))-1/10*(5/4)

theorem reserve_threshold (p : ℝ) :
    twoLow p < twoHigh p ↔ 3/17 < p := by
  unfold twoLow twoHigh benefit
  constructor <;> intro h <;> linarith

theorem reserve_positive (p : ℝ) (hp : p ≤ 3/17) : 0 < twoLow p := by
  unfold twoLow benefit
  linarith

theorem high_positive (p : ℝ) (hp : 0 ≤ p) : 0 < twoHigh p := by
  unfold twoHigh benefit
  linarith

theorem marginal_falls (x y : ℝ) (hx : 1 ≤ x) (hxy : x < y) :
    y^2*(25/16-y^2) < x^2*(25/16-x^2) := by
  have hy : x^2 < y^2 := by nlinarith
  have pos : 0 < x^2+y^2-25/16 := by nlinarith
  nlinarith [mul_pos (sub_pos.mpr hy) pos]

theorem upper_root (z d : ℝ) (hd : d^2 = (25/16:ℝ)^2-4*z^2) :
    ((25/16+d)/2)*(25/16-(25/16+d)/2) = z^2 := by nlinarith

end
end RaySlip
