import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Finite variance comparison, conditional load moments and selection steps.
    Continuous convolution and the torus dimension argument are in KIT_SLACK.md. -/
namespace KitSlack

noncomputable section

def minus (t : ℝ) := (1/2 + t^2 + t)/2
def hold (t : ℝ) := 1/2 - t^2
def plus (t : ℝ) := (1/2 + t^2 - t)/2

theorem probabilities (t : ℝ) (a : -(1/2) ≤ t) (b : t ≤ 1/2) :
    0 < minus t ∧ 0 < hold t ∧ 0 < plus t ∧ minus t + hold t + plus t = 1 := by
  unfold minus hold plus
  refine ⟨?_,?_,?_,?_⟩
  · nlinarith [sq_nonneg (t+1/2)]
  · nlinarith
  · nlinarith [sq_nonneg (t-1/2)]
  · ring

theorem mean (t h : ℝ) :
    minus t*(1/2+h*(t-1)) + hold t*(1/2+h*t) + plus t*(1/2+h*(t+1)) = 1/2 := by
  unfold minus hold plus
  ring

theorem second (t h : ℝ) :
    minus t*(1/2+h*(t-1))^2 + hold t*(1/2+h*t)^2 + plus t*(1/2+h*(t+1))^2 =
      1/4 + h^2/2 := by
  unfold minus hold plus
  ring

def shape (x : ℝ) := 1/2+x/2-x^3

theorem first_lag (t h : ℝ) (lo : -(1/2) ≤ t) (hi : t ≤ 1/2) (hh : 0 < h) :
    minus t*max (2*h*(t-1)) 0 + hold t*max (2*h*t) 0 +
      plus t*max (2*h*(t+1)) 0 = h * shape |t| := by
  rw [max_eq_right (show 2*h*(t-1) ≤ 0 by nlinarith),
      max_eq_left (show 0 ≤ 2*h*(t+1) by nlinarith)]
  unfold minus hold plus shape
  rcases le_total 0 t with ht|ht
  · rw [abs_of_nonneg ht, max_eq_left (by positivity : 0 ≤ 2*h*t)]
    ring
  · rw [abs_of_nonpos ht, max_eq_right (by nlinarith : 2*h*t ≤ 0)]
    ring

theorem nonconstant : shape 0 < shape (1/2) := by
  unfold shape
  norm_num

-- For a finite phase grid, this is the entire sign calculation for the
-- difference of collision probabilities given matched half-sums.
theorem variance {ι : Type} [Fintype ι] (p f : ι → ℝ) (b : ℝ)
    (mass : ∑ i, p i = 1) (avg : ∑ i, p i * f i = b) :
    (∑ i, p i * f i^2) - b^2 = ∑ i, p i * (f i-b)^2 := by
  have h : ∀ i, p i * (f i-b)^2 =
      p i * f i^2 - (p i * f i)*(2*b) + p i * b^2 := by
    intro i
    ring
  simp_rw [h]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
      ← Finset.sum_mul, mass, avg]
  ring

theorem gain {ι : Type} [Fintype ι] (p f : ι → ℝ) (b : ℝ)
    (mass : ∑ i, p i = 1) (avg : ∑ i, p i * f i = b)
    (hp : ∀ i, 0 < p i) (hne : ∃ i, f i ≠ b) :
    1 - (∑ i, p i * f i^2) < 1 - b^2 := by
  obtain ⟨j,hj⟩ := hne
  have h : 0 < (∑ i, p i * f i^2) - b^2 := by
    rw [variance p f b mass avg]
    exact Finset.sum_pos' (fun i _ => mul_nonneg (hp i).le (sq_nonneg _))
      ⟨j, Finset.mem_univ _, mul_pos (hp j) (sq_pos_of_ne_zero (sub_ne_zero.mpr hj))⟩
  linarith

-- Scale each person's payoff by group size d. b is the common baseline.
def pay (d b g c a k : ℝ) := b + g - (1-a)*d*c - a*k*c
def other (b g c a k : ℝ) := b + g - a*k*c

theorem within_group (d b g c a k : ℝ) (hd : 0 < d) (hc : 0 < c) (ha : a < 1) :
    pay d b g c a k < other b g c a k := by
  unfold pay other
  linarith [mul_pos (mul_pos (sub_pos.mpr ha) hd) hc]

theorem total (d b g c a k : ℝ) :
    k * pay d b g c a k + (d-k) * other b g c a k = d*(b+g-k*c) := by
  unfold pay other
  ring

theorem least_one (k c g : ℝ) (hk : 1 < k) (hc : 0 < c) :
    g-k*c < g-c := by nlinarith

theorem difference (d b g c a k : ℝ) :
    pay d b g c a (k+1) - other b g c a k = -c*(d-(d-1)*a) := by
  unfold pay other
  ring

theorem invasion (d c g a : ℝ) (hd : 1 < d) (hc : 0 < c) :
    0 < g - c*(d-(d-1)*a) ↔ (d*c-g)/((d-1)*c) < a := by
  rw [div_lt_iff₀ (mul_pos (sub_pos.mpr hd) hc)]
  constructor <;> intro h <;> linarith

theorem intermediate (d c g : ℝ) (hd : 1 < d) (hc : 0 < c)
    (worth : c < g) (costly : g < d*c) :
    0 < (d*c-g)/((d-1)*c) ∧ (d*c-g)/((d-1)*c) < 1 := by
  have h := mul_pos (sub_pos.mpr hd) hc
  exact ⟨div_pos (sub_pos.mpr costly) h, (div_lt_iff₀ h).mpr (by linarith)⟩

end
end KitSlack
