import Mathlib

/- Local settlement of rotor offspring. See CLOCK_RAY_NEST.md for the
   rate assumptions, dynamics and finite-state certificate. -/
namespace RayNest
noncomputable section

def w (p : ℝ) := 208/225 + 23/900*p
def r : ℝ := 96/247
def d : ℝ := 23/243
def z (p : ℝ) := p*(1-p)
def change (p m : ℝ) := (23/450*z p - 27/50*m)/2

theorem source_rates :
    ((2/5:ℝ)+3/2)-(8/9+24/25) = 23/450 ∧
    (3/2:ℝ)-24/25 = 27/50 ∧
    ((2/5)*(3/2)/(2/5+3/2)+(8/9)*(24/25)/(8/9+24/25))/2 = r := by
  norm_num [r]

theorem parent_inventory (p m : ℝ) :
    ((p-m)*(2/5+3/2)+m*(2/5+3/2)+m*(8/9+24/25)+
      (1-p-m)*(8/9+24/25))/2 = w p ∧
    ((p-m)*(2/5+3/2)+m*(2/5)+m*(24/25))/2 = p*w p+change p m := by
  unfold w change z
  constructor <;> ring

theorem packet (a b : ℝ) (h : 0 < a+b) :
    (a+b)/2*(2*(a/(a+b))^2 + 2*(a/(a+b))*(b/(a+b))) = a ∧
    (a+b)/2*2*(a/(a+b))*(b/(a+b)) = a*b/(a+b) := by
  constructor <;> field_simp

theorem migrant (p m N W : ℝ) :
    N*((1-p-m)-m)+(W-N)*((p-m)-m) =
      2*W*(z p-m)+(1-2*p)*(N-p*W) := by
  unfold z
  ring

def mixedRate (p m k : ℝ) :=
  (1-k)*(r-w p)*m + k*(2*w p*(z p-m)+(1-2*p)*change p m)
def selection (q : ℝ) := 27/100*(d-q)
def drift (p q k : ℝ) :=
  2*k*w p*(1-q) - (1-k)*(w p-r)*q + (k-q)*(1-2*p)*selection q
def crossRate (p k : ℝ) := 2*k*w p*(1-d)-(1-k)*(w p-r)*d
def damping (p q k : ℝ) :=
  2*k*w p + (1-k)*(w p-r) + (k-q)*(1-2*p)*27/100

theorem normalise (p q : ℝ) : change p (z p*q) = z p * selection q := by
  unfold change selection d
  ring

theorem quotient (p q k : ℝ) :
    mixedRate p (z p*q) k - q*(1-2*p)*change p (z p*q) = z p*drift p q k := by
  unfold mixedRate drift
  rw [normalise]
  ring

theorem decomposition (p q k : ℝ) :
    drift p q k = crossRate p k - damping p q k*(q-d) := by
  unfold drift crossRate damping selection
  ring

theorem feasible (p q : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) (hq : 0 ≤ q)
    (h1 : q*p ≤ 1) (h2 : q*(1-p) ≤ 1) :
    |q*(1-2*p)| ≤ 1 := by
  rw [abs_le]
  constructor <;> nlinarith

theorem coercive (p q k : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hk : 0 ≤ k) (h : |q*(1-2*p)| ≤ 1) :
    1/4 < damping p q k := by
  have hq := (abs_le.mp h).2
  have h0 : 1/4 < w p - r - 27/100 := by unfold w r; linarith
  have h1 : 0 ≤ k*(w p+r+(1-2*p)*27/100) := by
    apply mul_nonneg hk
    unfold w r
    linarith
  unfold damping
  linarith

def lo : ℝ := 42803/1455643
def hi : ℝ := 63779/2128699

theorem endpoint_signs (k : ℝ) :
    (0 < crossRate 0 k ↔ lo < k) ∧ (0 < crossRate 1 k ↔ hi < k) ∧
    (crossRate 0 k = 0 ↔ k = lo) ∧ (crossRate 1 k = 0 ↔ k = hi) := by
  unfold crossRate w r d lo hi
  refine ⟨?_, ?_, ?_, ?_⟩ <;> constructor <;> intro h <;> linarith

theorem interpolate (p k : ℝ) :
    crossRate p k = (1-p)*crossRate 0 k+p*crossRate 1 k := by
  unfold crossRate w
  ring

theorem threshold_order : 0 < lo ∧ lo < hi ∧ hi < 1 := by norm_num [lo, hi]

theorem two_basins (p : ℝ) :
    crossRate p (5609447/188952607) = (1-2*p)*crossRate 0 (5609447/188952607) ∧
    0 < crossRate 0 (5609447/188952607) := by
  unfold crossRate w r d
  constructor
  · ring
  · norm_num

theorem negative_cross (p k : ℝ) (hp : 0 < p) (hp' : p < 1) (hk : k ≤ lo) :
    crossRate p k < 0 := by
  have e : crossRate 0 k ≤ 0 := le_of_not_gt (mt (endpoint_signs k).1.mp (not_lt.mpr hk))
  have f : crossRate 1 k < 0 := by
    have h : k < hi := hk.trans_lt threshold_order.2.1
    unfold crossRate w r d
    unfold hi at h
    linarith
  rw [interpolate]
  exact add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos (by linarith) e)
    (mul_neg_of_pos_of_neg hp f)

theorem positive_cross (p k : ℝ) (hp : 0 < p) (hp' : p < 1) (hk : hi ≤ k) :
    0 < crossRate p k := by
  have e : 0 < crossRate 0 k := (endpoint_signs k).1.mpr (threshold_order.2.1.trans_le hk)
  have f : 0 ≤ crossRate 1 k := by
    unfold crossRate w r d
    unfold hi at hk
    linarith
  rw [interpolate]
  exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) e) (mul_nonneg hp.le f)

theorem above (p q k : ℝ) (hd : d ≤ q) (hb : 1/4 < damping p q k) :
    drift p q k ≤ crossRate p k - (q-d)/4 := by
  rw [decomposition]
  nlinarith [mul_nonneg (sub_nonneg.mpr hb.le) (sub_nonneg.mpr hd)]

theorem below (p q k : ℝ) (hd : q ≤ d) (hb : 1/4 < damping p q k) :
    crossRate p k + (d-q)/4 ≤ drift p q k := by
  rw [decomposition]
  nlinarith [mul_nonneg (sub_nonneg.mpr hb.le) (sub_nonneg.mpr hd)]

theorem initial_fall (p : ℝ) (hp : 0 < p) (hp' : p < 1) :
    change p (z p) < 0 := by
  have hz : 0 < z p := mul_pos hp (sub_pos.mpr hp')
  unfold change
  linarith

theorem logit_rate (p q : ℝ) (hp : 0 < p) (hp' : p < 1) :
    change p (z p*q)/p + change p (z p*q)/(1-p) = selection q := by
  rw [normalise]
  have hn := sub_pos.mpr hp'
  unfold z
  field_simp
  ring

open Finset

/-- Strict integer residual certificates can bound any harmonic function
    on the transient states, independent of how the candidate was found. -/
theorem comparison {ι : Type*} [Fintype ι] [Nonempty ι] (edge : ι → ι → ℝ)
    (f g : ι → ℝ) (hne : ∀ i j, 0 ≤ edge i j)
    (proof : ∀ i, f i ≤ g i ∨
      (∑ j, edge i j * (f i - f j)) < ∑ j, edge i j * (g i - g j)) :
    ∀ i, f i ≤ g i := by
  obtain ⟨a, _, ha⟩ := exists_max_image univ (fun i => f i - g i) univ_nonempty
  have h : f a ≤ g a := by
    rcases proof a with h | h
    · exact h
    exfalso
    apply (not_le_of_gt h)
    refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (hne a j)
    have hj : f j - g j ≤ f a - g a := ha j (mem_univ j)
    linarith
  intro i
  have hi : f i - g i ≤ f a - g a := ha i (mem_univ i)
  linarith

theorem neutral_sandwich :
    (109:ℝ)/10000 < 2/128 ∧ (2:ℝ)/128 < 202/10000 := by norm_num

end
end RayNest
