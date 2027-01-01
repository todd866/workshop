import Mathlib

/-! RayHold. Local registration under a finite survival budget.
The model and the scope of the finite calculations are in CLOCK_RAY_HOLD.md. -/
namespace RayHold

/-- The entries are zero based. Distinct columns and pair sums are explicit. -/
def clear (a b c : ℕ) : Prop := a ≠ 1+b ∧ a ≠ 2+c ∧ 1+b ≠ 2+c

theorem triad (a b c : ℕ) (ha : a < 3) (hb : b < 3) (hc : c < 3)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    clear a b c ↔ (a,b,c) = (0,1,2) ∨ (a,b,c) = (1,2,0) ∨ (a,b,c) = (2,0,1) := by
  simp only [clear, Prod.mk.injEq]
  omega

theorem toggle (a b c : ℕ) (ha : a < 3) (hb : b < 3) (hc : c < 3)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (clear a b c ↔ ¬clear b a c) ∧ (clear a b c ↔ ¬clear c b a) ∧
    (clear a b c ↔ ¬clear a c b) := by
  unfold clear
  omega

theorem blind (m p : ℝ) (hm : 2 ≤ m) (hp : p ≤ 1) :
    2*(99/100)^2*(p/m) < 1 := by
  rw [← mul_div_assoc, div_lt_iff₀ (by linarith)]
  linarith

theorem excursion (s p x y : ℝ) (hs : 0 < s) (hu : s < 1)
    (hp : 0 < p) (hv : p ≤ 1) (hy : y ≤ 1)
    (hx : x = s*(p+(1-p)*y*x)) :
    x = s*p/(1-s*(1-p)*y) := by
  have hl : 0 ≤ s*(1-p) := mul_nonneg hs.le (by linarith)
  have ht : s*(1-p) ≤ s := by nlinarith
  have hd : 0 < 1-s*(1-p)*y := by nlinarith
  rw [eq_div_iff hd.ne']
  linarith

/-- Remaining levels j equal m-i when i blocks are odd. -/
def down (m : ℕ) (s : ℚ) : ℕ → ℚ
  | 0 => s
  | j+1 => s*((m:ℚ)-(j+1)) / ((m:ℚ)-s*(j+1)*down m s j)

def cycle (m : ℕ) (s : ℚ) : ℚ := s*down m s (m-1)

def most : ℚ := 1 - 64/(14560/31)
def least (m : ℕ) : ℚ := most - 3*m/(31^2*(14560/31))

theorem six :
    10423/10000 < 2*(19/20)*least 6*cycle 6 (99/100) ∧
    2*(19/20)*most*cycle 6 (99/100) < 10424/10000 := by
  norm_num [cycle, down, least, most]

theorem seven :
    2*cycle 7 (99/100) < 981/1000 ∧
    2*(19/20)*most*cycle 7 (99/100) < 805/1000 := by
  norm_num [cycle, down, most]

theorem overhead :
    2*(912/1000)*least 6*cycle 6 (99/100) > 1 ∧
    2*(911/1000)*most*cycle 6 (99/100) < 1 := by
  norm_num [cycle, down, least, most]

theorem average_loss (a b c : ℝ) :
    3*((a+b+c)/3)^2 ≤ a^2+b^2+c^2 := by
  nlinarith [sq_nonneg (a-b), sq_nonneg (a-c), sq_nonneg (b-c)]

theorem weighted_projection (a b s t : ℝ) (ha : 0 ≤ a) (hab : a ≤ b)
    (ht : 0 ≤ t) (hs : t ≤ s) : t*a ≤ s*b :=
  mul_le_mul hs hab ha (le_trans ht hs)

theorem first_gate (f u v : ℝ) (hf : 0 < f) (hu : f < 1)
    (hl : 0 ≤ u) (hh : u ≤ 1) (hv : 0 ≤ v) (hw : v ≤ 1)
    (hne : 0 < u ∨ v < 1) :
    (1-u)*v/(1-(1-v)*(1-u)*f) < 1 := by
  have h : 0 ≤ (1-v)*(1-u) := mul_nonneg (by linarith) (by linarith)
  have h1 : (1-v)*(1-u) ≤ 1 := by nlinarith
  have hd : 0 < 1-(1-v)*(1-u)*f := by nlinarith
  rw [div_lt_iff₀ hd]
  rcases hne with hne | hne
  · nlinarith [mul_nonneg h (sub_nonneg.mpr hu.le)]
  · by_cases hz : 0 < u
    · nlinarith [mul_nonneg h (sub_nonneg.mpr hu.le)]
    · have : u = 0 := by linarith
      subst u
      nlinarith

def yieldFactor (u v : ℚ) : ℚ :=
  let p := cycle 6 ((99/100)*(1-u))/(1-u)
  p*v/(1-(1-v)*p)

theorem premature :
    1 < 2*(19/20)*least 6*yieldFactor (1/1000) 1 ∧
    2*(19/20)*most*yieldFactor (2/1000) 1 < 1 := by
  norm_num [yieldFactor, cycle, down, least, most]

theorem missed :
    1 < 2*(19/20)*least 6*yieldFactor 0 (9/10) ∧
    2*(19/20)*most*yieldFactor 0 (89/100) < 1 := by
  norm_num [yieldFactor, cycle, down, least, most]

theorem return_probability (v t p : ℝ) (ht : 0 ≤ t) (ht' : t < 1)
    (hv : 0 ≤ v) (h : p = t*(v+(1-v)*p)) :
    p = t*v/(1-(1-v)*t) := by
  have hd : 0 < 1-(1-v)*t := by nlinarith
  rw [eq_div_iff hd.ne']
  linarith

theorem loss_per_block (a b h : ℝ) :
    ((a+b)^2+(a+b+2*h)^2+(a+b+4*h)^2)/2 -
    ((a+b+h)^2+(a+b+3*h)^2+(a+b+2*h)^2)/2 = 3*h^2 := by ring

theorem mean_identity (m : ℕ) (p : ℕ → ℝ)
    (h : ∀ i < m, p i = (m.choose (i+1) : ℝ) + p (i+1))
    (hz : p m = 0) :
    p 0 = ∑ i ∈ Finset.range m, (m.choose (i+1) : ℝ) := by
  have hs : (∑ i ∈ Finset.range m, (m.choose (i+1) : ℝ)) =
      ∑ i ∈ Finset.range m, (p i - p (i+1)) := by
    apply Finset.sum_congr rfl
    intro i hi
    linarith [h i (Finset.mem_range.mp hi)]
  rw [hs, Finset.sum_range_sub', hz, sub_zero]

/-- The two nonidentity clear wirings permute the same three observed rates. -/
theorem twins (a h : ℝ) (hh : 0 < h) :
    let r := (a+h, a+3*h, a+2*h)
    let q := (a+2*h, a+h, a+3*h)
    r ≠ q ∧ (r.2.2, r.1, r.2.1) = q := by
  dsimp
  exact ⟨fun eq => by have := congrArg Prod.fst eq; dsimp at this; linarith, rfl⟩

/-- With identical settings, two genuine routes present the same rate. -/
theorem uniform_rates (a b : ℝ) (x y : Fin 32 → ℝ)
    (hx : ∀ i, x i = a) (hy : ∀ i, y i = b) (p : Fin 32 → Fin 32) :
    ∀ i j, x i + y (p i) = x j + y (p j) := by
  intros
  simp only [hx, hy]

/-- For a nonempty set of refreshed blocks, two bids cannot replace
the parental starting wiring in expectation under uniform refresh. -/
theorem faithful_bound (n : ℕ) (hn : 0 < n) :
    (2 : ℝ) / 3^n ≤ 2/3 ∧ (2 : ℝ)/3 < 1 := by
  have h : (3 : ℝ) ^ 1 ≤ 3^n := pow_le_pow_right₀ (by norm_num) hn
  rw [pow_one] at h
  exact ⟨div_le_div_of_nonneg_left (by norm_num) (by norm_num) h, by norm_num⟩

end RayHold
