import Mathlib

namespace RayLocality

theorem speed {a x y : ℝ} (h : 0 < a) (ha : a ≤ 725)
    (hx : 0 < x) (hx' : x ≤ 101/10000) (hy : 0 < y) (hy' : y ≤ 101/10000)
    {p : ℝ} (hp : 0 < p) (hp' : p ≤ 4) :
    |x-y|/200 ≤ 2*|x-y|/(p*(a*x+2)*(a*y+2)) := by
  have hu : a*x+2 ≤ 10 := by nlinarith
  have hv : a*y+2 ≤ 10 := by nlinarith
  have hw : p*(a*x+2)*(a*y+2) ≤ 400 := by
    have hh : p*(a*x+2) ≤ 40 := by nlinarith
    nlinarith [show 0 < p*(a*x+2) by positivity]
  rw [div_le_div_iff₀ (by norm_num : (0:ℝ)<200) (by positivity)]
  nlinarith [abs_nonneg (x-y)]

theorem miss {x : ℝ} (hx : x/200 ≤ 1/100000000) :
    2*x/(4/100000) ≤ 1/10 := by linarith

theorem odds {u p : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1/10) (hp : 1/4 ≤ p) :
    15/16 ≤ (1+u-1/16)/(1+u) ∧
    (1+u-1/16)/(1+u) ≤ 83/88 ∧
    89/88 ≤ (1+u-1/16+(p-u)/2)/(1+u) := by
  have h : 0 < 1+u := by linarith
  rw [le_div_iff₀ h, div_le_iff₀ h, le_div_iff₀ h]
  constructor
  · linarith
  · constructor <;> linarith

theorem edge {u p c r : ℝ} (h : 0 ≤ u) :
    1 < (1+u-c+r*(p-u))/(1+u) ↔ c < r*(p-u) := by
  rw [lt_div_iff₀ (by linarith : 0 < 1+u)]
  constructor <;> intro a <;> linarith

theorem increment {x y z a b : ℝ} (h : (a+b)*y = a*z+b*x) :
    a*(z-y) = b*(y-x) := by linarith

def series (r : ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => 1+r*series r n

theorem bound {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 88/89) (n : ℕ) :
    0 ≤ series r n ∧ series r n ≤ 89 := by
  induction n with
  | zero => simp [series]
  | succ n ih =>
    rw [series]
    constructor
    · linarith [mul_nonneg hr ih.1]
    · nlinarith [mul_le_mul hr' ih.2 ih.1 (by norm_num)]

theorem uniform {r t : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 88/89) (ht : 0 ≤ t)
    (ht' : t ≤ 16/15) (n : ℕ) : 1/96 < 1/(1+t*series r n) := by
  obtain ⟨hs, hu⟩ := bound hr hr' n
  rw [lt_div_iff₀ (by positivity : 0 < 1+t*series r n)]
  linarith [mul_le_mul ht' hu hs (by norm_num)]

theorem telescope {r t f : ℝ} (v : ℕ → ℝ) (n : ℕ) (h : v 0 = f)
    (step : ∀ i < n, v (i+1) = f*(1+t)+r*(v i-f)) :
    v n = f*(1+t*series r n) := by
  induction n with
  | zero => simp [series, h]
  | succ n ih =>
    rw [step n (by omega), ih (fun i hi => step i (by omega)), series]
    ring

theorem propagate {r t f : ℝ} (v : ℕ → ℝ) (n : ℕ) (h : v 0 = f)
    (first : v 1 = f*(1+t))
    (step : ∀ i < n, v (i+2)-v (i+1) = r*(v (i+1)-v i)) :
    v n = f*(1+t*series r n) := by
  apply telescope v n h
  intro i hi
  induction i with
  | zero => simp [first, h]
  | succ i ih =>
    have hw := ih (by omega)
    linarith [step i (by omega)]

theorem control (r : ℝ) (hr : 0 ≤ r) (n : ℕ) :
    r^n ≤ 1+r*series r n := by
  induction n with
  | zero => simp [series]
  | succ n ih =>
    rw [pow_succ', series]
    linarith [mul_le_mul_of_nonneg_left ih hr]

end RayLocality
