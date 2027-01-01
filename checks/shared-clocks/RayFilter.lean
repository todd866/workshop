import Mathlib

/- Finite algebra for CLOCK_RAY_FILTER.md. The load, phase distributions,
   Fourier averages and their connection to these results are in the note. -/
namespace RayFilter
open Finset

noncomputable def store (x : ℝ) := x - x^2/2

theorem split (x : ℝ) : x^2/2 + (1-x)*x = store x := by
  unfold store
  ring

theorem deficit (x m : ℝ) :
    store m + (1-m)*(x-m) - store x = (x-m)^2/2 := by
  unfold store
  ring

theorem average {ι : Type*} (s : Finset ι) (x w : ι → ℝ) (m : ℝ)
    (hw : ∑ i ∈ s, w i = 1) (hm : ∑ i ∈ s, w i*x i = m) :
    store m - ∑ i ∈ s, w i * store (x i) = ∑ i ∈ s, w i * ((x i-m)^2/2) := by
  have h : ∀ i, w i * ((x i-m)^2/2) =
      w i * store m + w i*x i*(1-m) - w i*(m*(1-m)) - w i*store (x i) := by
    intro i
    rw [← deficit]
    ring
  simp_rw [h]
  rw [sum_sub_distrib, sum_sub_distrib, sum_add_distrib, ← sum_mul,
      ← sum_mul, ← sum_mul, hw, hm]
  ring

theorem spectrum (x : ℝ) :
    ((1+Real.cos x)/2)^2 =
      (6 + 8*Real.cos x + 2*Real.cos (2*x))/16 := by
  rw [Real.cos_two_mul]
  ring

theorem charges :
    (6:ℚ)^3 = 216 ∧ 6^3+2*4^2*1 = 248 ∧
    (6^2+2*4^2+2*1^2)*6 = 420 ∧
    2*6*16^2-6^2*16 = 2496 ∧
    2*6*16^2-(6^2+2*4^2+2*1^2)*16 = 1952 := by norm_num

theorem stencil (i j k : ℤ) (hi : -2 ≤ i ∧ i ≤ 2) (hj : -2 ≤ j ∧ j ≤ 2)
    (hk : -2 ≤ k ∧ k ≤ 2) (h : i+j+k=0) (a : i ≠ 0) (b : j ≠ 0) (c : k ≠ 0) :
    (i = j ∧ k = -2*i) ∨ (i = k ∧ j = -2*i) ∨ (j = k ∧ i = -2*j) := by
  omega

noncomputable def score (r s k : ℝ) :=
  r * store (s/4096) + (1-r) * ((3-k)*store (2496/4096)+k*store (1952/4096))/3

theorem beatsFree {r : ℝ} (h : 0 < r) : score r 216 0 < score r 248 0 := by
  unfold score store
  linarith

theorem switch (r : ℝ) :
    score r 924 3 - score r 248 0 = (3623*r-1088)*(1872:ℝ)/33554432 := by
  unfold score store
  ring

theorem beatsPair {r : ℝ} (h : r ≤ 1088/3623) : score r 420 1 < score r 248 0 := by
  unfold score store
  linarith

theorem lockPair {r : ℝ} (h : 1088/3623 ≤ r) : score r 420 1 < score r 924 3 := by
  unfold score store
  linarith

theorem contest {r : ℝ} (hp : 0 < r) (hl : r < 1088/3623) :
    score r 216 0 < score r 248 0 ∧ score r 420 1 < score r 248 0 ∧
    score r 924 3 < score r 248 0 := by
  exact ⟨beatsFree hp, beatsPair hl.le, by linarith [switch r]⟩

theorem reversal {r : ℝ} (h : 1088/3623 < r) :
    score r 248 0 < score r 924 3 ∧ score r 420 1 < score r 924 3 := by
  exact ⟨by linarith [switch r], lockPair h.le⟩

/-- All surviving harmonics for isolated triples with sufficiently spaced rates. -/
theorem resonance (i j k q : ℤ) (hi : -2 ≤ i ∧ i ≤ 2) (hj : -2 ≤ j ∧ j ≤ 2)
    (hk : -2 ≤ k ∧ k ≤ 2) (hq : 3 ≤ q) :
    i+(1+q)*j+(1+2*q)*k = 0 ↔ i=k ∧ j= -2*k := by
  constructor
  · intro h
    rcases lt_trichotomy (j+2*k) 0 with ha | ha | ha
    · have hb : i+4*j+7*k < 0 := by omega
      nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hq) ha.le]
    · have hb : i+j+k = 0 := by nlinarith [congrArg (fun x => q*x) ha]
      omega
    · have hb : 0 < i+4*j+7*k := by omega
      nlinarith [mul_nonneg (sub_nonneg.mpr hq) ha.le]
  · rintro ⟨rfl, rfl⟩
    ring

theorem short (q : ℤ) (h : 0 ≤ q ∧ q < 3) :
    ∃ i j k : ℤ, (-2 ≤ i ∧ i ≤ 2) ∧ (-2 ≤ j ∧ j ≤ 2) ∧ (-2 ≤ k ∧ k ≤ 2) ∧
      i+(1+q)*j+(1+2*q)*k=0 ∧ i ≠ k := by
  obtain hq | hq | hq : q=0 ∨ q=1 ∨ q=2 := by omega
  · exact ⟨1, -1, 0, by norm_num [hq]⟩
  · exact ⟨2, -1, 0, by norm_num [hq]⟩
  · exact ⟨2, 1, -1, by norm_num [hq]⟩

theorem free (i j k : ℤ) (hi : -2 ≤ i ∧ i ≤ 2) (hj : -2 ≤ j ∧ j ≤ 2)
    (h : i+3*j+9*k = 0) : i=0 ∧ j=0 ∧ k=0 := by omega

theorem cheaper {q : ℝ} (h : 3 ≤ q) :
    66 ≤ 1+(1+q)^2+(1+2*q)^2 ∧ (1+(1+q)^2+(1+2*q)^2 = 66 ↔ q=3) := by
  constructor
  · nlinarith
  · constructor
    · intro he
      nlinarith
    · intro he
      norm_num [he]

theorem spacing {x y i j : ℝ} (h : i ≤ j) (hg : j-i ≤ y-x) :
    (j-i)^2 ≤ (y-x)^2 := by nlinarith

theorem pairSum (n : ℕ) (x : ℕ → ℝ) :
    (∑ i ∈ range n, ∑ j ∈ range n, (x i - x j)^2) =
    2*n*(∑ i ∈ range n, (x i)^2) - 2*(∑ i ∈ range n, x i)^2 := by
  simp_rw [sub_sq, sum_add_distrib, sum_sub_distrib, sum_const, card_range,
    nsmul_eq_mul, ← mul_sum, ← sum_mul, ← mul_sum]
  ring

theorem baseSum (n : ℕ) :
    (∑ i ∈ range n, (i:ℝ)) = n*((n:ℝ)-1)/2 ∧
    (∑ i ∈ range n, (i:ℝ)^2) = n*((n:ℝ)-1)*(2*n-1)/6 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ, ih.1, ih.2, Nat.cast_succ]
    constructor <;> ring

/-- The sorted digit sums are supplied with their variance identity. -/
theorem packing (n : ℕ) (x : ℕ → ℝ) (p cost : ℝ)
    (hn : 0 < n)
    (hg : ∀ i < n, ∀ j < n, i ≤ j → (j:ℝ)-i ≤ x j-x i)
    (hv : (n:ℝ)*(∑ i ∈ range n, (x i)^2) - (∑ i ∈ range n, x i)^2 =
      (n:ℝ)^2 * p*(p+2)*cost/12) :
    (n:ℝ)^2 - 1 ≤ p*(p+2)*cost := by
  have h : (∑ i ∈ range n, ∑ j ∈ range n, ((i:ℝ)-j)^2) ≤
      (∑ i ∈ range n, ∑ j ∈ range n, (x i-x j)^2) := by
    refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
    rcases le_total j i with hji | hij
    · exact spacing (by exact_mod_cast hji) (hg j (mem_range.mp hj) i (mem_range.mp hi) hji)
    · rw [← neg_sq, neg_sub, ← neg_sq (x i-x j), neg_sub]
      exact spacing (by exact_mod_cast hij) (hg i (mem_range.mp hi) j (mem_range.mp hj) hij)
  rw [pairSum n (fun i => (i:ℝ)), pairSum, (baseSum n).1, (baseSum n).2] at h
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < (n:ℝ)^2 by positivity)
  linarith

theorem radix (p n : ℕ) :
    (((p:ℝ)+1)^(2*n)-1) + ((p:ℝ)+1)^(2*n)*((p:ℝ)*(p+2)) =
      ((p:ℝ)+1)^(2*(n+1))-1 := by
  rw [Nat.mul_succ, pow_add]
  ring

/-- Conditional on a pairing law, an invasion test for a new architecture. -/
noncomputable def margin (w f c a x : ℝ) :=
  a*w+(1-a)*(x*w+(1-x)*c) - (a*f+(1-a)*(x*c+(1-x)*f))

theorem rare (w f c a : ℝ) : margin w f c a 0 = a*(w-c)-(f-c) := by
  unfold margin
  ring

theorem founder {w f c a : ℝ} (hw : c < w) :
    0 < margin w f c a 0 ↔ (f-c)/(w-c) < a := by
  rw [rare, sub_pos, div_lt_iff₀ (sub_pos.mpr hw)]

theorem mass {w f c : ℝ} (hf : c < f) (hw : f < w) (x : ℝ) :
    0 < margin w f c 0 x ↔ (f-c)/(w+f-2*c) < x := by
  rw [div_lt_iff₀ (by linarith : 0 < w+f-2*c)]
  unfold margin
  constructor <;> intro h <;> linarith

theorem selection {a b x : ℝ} (hx : 0 < x) (hy : x < 1)
    (h : 0 < x*a+(1-x)*b) :
    x < x*a/(x*a+(1-x)*b) ↔ b < a := by
  rw [lt_div_iff₀ h, ← sub_pos]
  rw [show x*a-x*(x*a+(1-x)*b) = x*(1-x)*(a-b) by ring]
  rw [mul_pos_iff_of_pos_left (mul_pos hx (sub_pos.mpr hy)), sub_pos]

end RayFilter
