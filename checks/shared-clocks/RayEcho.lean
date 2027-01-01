import Mathlib

/- Energy lost in a two-station exchange. The device model, grid kernel and
   discrete population argument are given in CLOCK_RAY_ECHO.md. -/
namespace RayEcho
noncomputable section
open Finset

theorem split (x y : ℝ) :
    (x+y)^2/2 + (x-y)^2/2 = x^2 + y^2 := by ring

def mean (n : ℕ) (z : ℂ) := (∑ k ∈ range n, z^k)/(n : ℂ)

theorem project (n : ℕ) (hn : 0 < n) (u v f g : ℂ) (hu : u ≠ 0) :
    (∑ k ∈ range n, (u^k*f + v^k*g)/u^k)/(n : ℂ) - f =
    mean n (v/u)*g := by
  have h : ∀ k : ℕ, (u^k*f + v^k*g)/u^k = f + (v/u)^k*g := by
    intro k
    rw [div_pow]
    field_simp
  simp_rw [h]
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← sum_mul]
  unfold mean
  have hne : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp
  ring

theorem leak (s g : ℂ) :
    Complex.normSq (s*g)/2 = Complex.normSq g * Complex.normSq s/2 := by
  rw [map_mul, mul_comm]

theorem collision (n : ℕ) (hn : 0 < n) : mean n 1 = 1 := by
  have hne : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  simp [mean, hne]

theorem null_iff (n : ℕ) (hn : 0 < n) (z : ℂ) :
    mean n z = 0 ↔ z ≠ 1 ∧ z^n = 1 := by
  by_cases h : z = 1
  · subst z
    simp [collision n hn]
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  simp [mean, geom_sum_eq h, div_eq_zero_iff, hn', sub_eq_zero, h]

theorem repeat_gain (m : ℕ) (c : ℕ → ℝ) (hm : 0 < m) (r old : ℝ)
    (bound : ∑ i ∈ range m, c i ≤ m * (old - r)) :
    ∃ i ∈ range m, r ≤ old - c i := by
  by_contra! h
  have hlt : ∑ _i ∈ range m, (old - r) < ∑ i ∈ range m, c i :=
    sum_lt_sum_of_nonempty (nonempty_range_iff.mpr hm.ne') (by
      intro i hi
      linarith [h i hi])
  rw [sum_const, card_range, nsmul_eq_mul] at hlt
  exact (not_lt.mpr bound) hlt

theorem triple_gain (w old new : ℝ) (h : 2/5 ≤ w)
    (ho : 2*w ≤ old) (hn : new ≤ 1-w) : 1/5 ≤ old-new := by linarith

def valley (w : ℕ → ℝ) (b i : ℕ) := if i ≤ b then -w i else w i - 2*w b

theorem valley_step (w : ℕ → ℝ) (b i : ℕ)
    (down : i < b → w (i+1) ≤ w i) (up : b ≤ i → w i ≤ w (i+1)) :
    valley w b (i+1) - valley w b i = |w (i+1) - w i| := by
  unfold valley
  by_cases h : i < b
  · rw [ite_eq_left (show i+1 ≤ b by omega), ite_eq_left h.le, abs_of_nonpos (sub_nonpos.mpr (down h))]
    ring
  have h' : b ≤ i := by omega
  rw [ite_eq_right (show ¬ i+1 ≤ b by omega), abs_of_nonneg (sub_nonneg.mpr (up h'))]
  split
  · have : i = b := by omega
    subst i
    ring
  · ring

theorem valley_sum (w : ℕ → ℝ) (m b : ℕ) (hb : b ≤ m) (he : w m = w 0)
    (down : ∀ i < b, w (i+1) ≤ w i) (up : ∀ i, b ≤ i → i < m → w i ≤ w (i+1)) :
    ∑ i ∈ range m, |w (i+1) - w i| = 2*w 0 - 2*w b := by
  have h : ∑ i ∈ range m, |w (i+1) - w i| =
      ∑ i ∈ range m, (valley w b (i+1) - valley w b i) := by
    refine sum_congr rfl fun i hi => ?_
    exact (valley_step w b i (down i) (fun h => up i h (mem_range.mp hi))).symm
  rw [h, sum_range_sub]
  unfold valley
  rw [ite_eq_left (Nat.zero_le b)]
  split
  · have : m = b := by omega
    subst m
    rw [he]
    ring
  · rw [he]
    ring

theorem weighted (x a : ℝ) (ha : |a| ≤ 1) : -|x| ≤ x*a := by
  have h : |x*a| ≤ |x| := by
    rw [abs_mul]
    simpa using mul_le_mul_of_nonneg_left ha (abs_nonneg x)
  exact (abs_le.mp h).1

def left (m : ℕ) (w a : ℕ → ℝ) := w 0 + ∑ i ∈ range m, w (i+1)*a i
def right (m : ℕ) (w a : ℕ → ℝ) := w 0 - ∑ i ∈ range m, w i*a i

theorem outward (m b : ℕ) (w a : ℕ → ℝ) (hb : b ≤ m) (he : w m = w 0)
    (down : ∀ i < b, w (i+1) ≤ w i) (up : ∀ i, b ≤ i → i < m → w i ≤ w (i+1))
    (ha : ∀ i < m, |a i| ≤ 1) :
    w b ≤ left m w a ∨ w b ≤ right m w a := by
  have h : ∑ i ∈ range m, -|w (i+1)-w i| ≤
      ∑ i ∈ range m, (w (i+1)*a i - w i*a i) := by
    refine sum_le_sum fun i hi => ?_
    rw [← sub_mul]
    exact weighted _ _ (ha i (mem_range.mp hi))
  rw [sum_neg_distrib, valley_sum w m b hb he down up, sum_sub_distrib] at h
  unfold left right
  by_contra! bad
  linarith [bad.1, bad.2]

theorem threshold (r measured actual : ℝ) (err : |measured - actual| ≤ r/4) :
    (r ≤ actual → r/2 ≤ measured) ∧ (r/2 ≤ measured → r/4 ≤ actual) := by
  obtain ⟨l,u⟩ := abs_le.mp err
  constructor <;> intro h <;> linarith

theorem charge (total old new : ℝ) :
    (total + old) - (total + new) = old - new := by ring

theorem path_bound (p : ℕ → ℝ) (d M : ℝ) (k : ℕ) (start : p 0 ≤ M) (stop : 0 ≤ p k)
    (steps : ∀ i < k, d ≤ p i - p (i+1)) : k*d ≤ M := by
  have h : ∑ _i ∈ range k, d ≤ ∑ i ∈ range k, (p i - p (i+1)) :=
    sum_le_sum fun i hi => steps i (mem_range.mp hi)
  rw [sum_const, card_range, nsmul_eq_mul, sum_range_sub'] at h
  linarith

theorem parity_read (same : Prop) (c : ℝ) (hs : same → c = 0 ∨ c = 1)
    (hd : ¬same → 0 < c ∧ c < 1) : same ↔ c = 0 ∨ c = 1 := by
  refine ⟨hs, fun h => ?_⟩
  by_contra bad
  obtain ⟨l,u⟩ := hd bad
  rcases h with h | h <;> linarith

end
end RayEcho
