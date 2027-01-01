import Mathlib

/-! RaySort. Energy sorting, selection with noisy inheritance and spacing estimates.
See CLOCK_RAY_SORT.md for the underlying oscillator and population assumptions. -/

namespace RaySort

open Finset

noncomputable def useful (a b : ℝ) : ℝ := (a+b)^2/2

theorem conserve (a b : ℝ) : useful a b + useful a (-b) = a^2+b^2 := by
  unfold useful
  ring

theorem exchange (a b c d : ℝ) :
    useful a c + useful b d - (useful a d + useful b c) = (b-a)*(d-c) := by
  unfold useful
  ring

theorem polarity (a b : ℝ) : useful a b - useful a (-b) = 2*a*b := by
  unfold useful
  ring

theorem optimal {n : ℕ} (a b : Fin n → ℝ) (ha : Monotone a) (hb : Monotone b)
    (p : Equiv.Perm (Fin n)) :
    (∑ i, useful (a i) (b (p i))) ≤ ∑ i, useful (a i) (b i) := by
  have hr := (ha.monovary hb).sum_mul_comp_perm_le_sum_mul (σ := p)
  have he := Equiv.sum_comp p (fun i => (b i)^2/2)
  have hu (x y : ℝ) : useful x y = x^2/2 + x*y + y^2/2 := by unfold useful; ring
  simp only [hu, Finset.sum_add_distrib]
  linarith

theorem signed_optimal {n : ℕ} (a b s : Fin n → ℝ) (ha : Monotone a) (hb : Monotone b)
    (pa : ∀ i, 0 ≤ a i) (pb : ∀ i, 0 ≤ b i)
    (hs : ∀ i, s i = 1 ∨ s i = -1) (p : Equiv.Perm (Fin n)) :
    (∑ i, useful (a i) (s i * b (p i))) ≤ ∑ i, useful (a i) (b i) := by
  refine le_trans ?_ (optimal a b ha hb p)
  apply Finset.sum_le_sum
  intro i _
  rcases hs i with h | h
  · simp [h]
  · rw [h, neg_one_mul]
    nlinarith [polarity (a i) (b (p i)), mul_nonneg (pa i) (pb (p i))]

theorem dual_gap {n : ℕ} (a b u v : Fin n → ℝ) (g : ℝ)
    (p : Equiv.Perm (Fin n)) (i j : Fin n) (hn : i ≠ j)
    (hi : p i ≠ i) (hj : p j ≠ j)
    (he : ∀ l, u l + v l = useful (a l) (b l))
    (hd : ∀ l r, (if l = r then 0 else g/2) ≤ u l + v r - useful (a l) (b r))
    (hg : 0 ≤ g) :
    g ≤ (∑ l, useful (a l) (b l)) - ∑ l, useful (a l) (b (p l)) := by
  let D := fun l => u l + v (p l) - useful (a l) (b (p l))
  have hle : (∑ l ∈ ({i,j} : Finset (Fin n)), D l) ≤ ∑ l, D l := by
    apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
    intro l _ _
    refine le_trans ?_ (hd l (p l))
    split <;> linarith
  rw [sum_insert (by simpa using hn : i ∉ ({j} : Finset (Fin n))), sum_singleton] at hle
  have hx := hd i (p i)
  have hy := hd j (p j)
  rw [ite_eq_right (Ne.symm hi)] at hx
  rw [ite_eq_right (Ne.symm hj)] at hy
  simp only [D, sum_sub_distrib, sum_add_distrib, Equiv.sum_comp] at hle
  simp only [← he, sum_add_distrib]
  linarith

theorem local_margin (a b c d : ℝ) :
    (a+b)/2*(d-c)-a*(d-c) = (b-a)*(d-c)/2 ∧
    b*(d-c)-(a+b)/2*(d-c) = (b-a)*(d-c)/2 := by constructor <;> ring

theorem retention (x y δ μ : ℝ) (hx : 0 < x) (hy : 0 < y) (hm : μ < 1)
    (h : (1-μ)*x ≤ y*(1-δ*(1-x))) :
    1/y ≤ ((1-δ)/(1-μ))*(1/x) + δ/(1-μ) := by
  have hp : 0 < 1-μ := by linarith
  field_simp
  linarith

theorem iterate (z : ℕ → ℝ) (a b : ℝ) (ha : 0 ≤ a)
    (h : ∀ n, z (n+1) ≤ a*z n+b) (c : ℝ) (hc : a*c+b = c) (n : ℕ) :
    z n ≤ c+a^n*(z 0-c) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    linarith [h n, mul_le_mul_of_nonneg_left ih ha]

theorem equilibrium (δ μ : ℝ) (hd : μ < δ) (hm : μ < 1) :
    (1-δ)/(1-μ) * (δ/(δ-μ)) + δ/(1-μ) = δ/(δ-μ) := by
  have hp : 0 < 1-μ := by linarith
  have hq : 0 < δ-μ := by linarith
  field_simp
  ring

theorem paired_void (x : ℝ) :
    max 0 (1-2*x) ≤ (1-x)^2 := by
  apply max_le (sq_nonneg _)
  nlinarith [sq_nonneg x]

theorem moment (q m v : ℝ) (hm : 0 < m) (hvar : v ≤ m)
    (hzero : q*m^2 ≤ v) : q ≤ 1/m := by
  rw [le_div_iff₀ hm]
  apply le_of_mul_le_mul_right _ hm
  nlinarith

theorem three_cycle :
    let a : ℝ := 1*1 + 2*2 + 3*4
    let b : ℝ := 1*2 + 2*4 + 3*1
    let c : ℝ := 1*4 + 2*1 + 3*2
    a-b ≠ ((a-b)+(a-c))/2 := by norm_num

theorem filter_step (x y μ F D m : ℝ) (hy : 0 ≤ y)
    (hf : 0 < F) (hu : m ≤ x*F + (1-x)*(F-D))
    (h : (1-μ)*x*F ≤ y*m) :
    (1-μ)*x ≤ y*(1-(D/F)*(1-x)) := by
  have hs := h.trans (mul_le_mul_of_nonneg_left hu hy)
  field_simp
  linarith

theorem close_count (k g : ℝ) (hk : 16 ≤ k)
    (hgap : 64 ≤ k^3*g^2) :
    15/4 ≤ (k-1)*(k*g/4)^2 := by
  have h : 0 ≤ (k-16)*(k^2*g^2) :=
    mul_nonneg (by linarith) (by positivity)
  linarith only [h, hgap]

theorem finite_example :
    4/5 < 1 - (15:ℝ)*16^2*(1/100)^2/2 ∧
    (∏ i ∈ Finset.range 16, (1-(i:ℚ)/200)) < 11/20 := by
  constructor
  · norm_num
  · norm_num [Finset.prod_range_succ]

theorem one_replacement (x y δ μ : ℝ) (hx : 0 < x) (hu : x ≤ 1) (hd : δ < 1)
    (hμ : μ < δ*(1-x))
    (h : (1-μ)*x ≤ y*(1-δ*(1-x))) : x < y := by
  have hi := mul_lt_mul_of_pos_right hμ hx
  have hp : 0 < 1-δ*(1-x) := by nlinarith
  apply lt_of_mul_lt_mul_right _ hp.le
  linarith

theorem stagger (x y a : ℝ) (hx : 0 < x) (hy : 0 < y)
    (ha : 0 ≤ a) (hb : a ≤ 1) :
    1/((1-a)*x+a*y) ≤ (1-a)*(1/x)+a*(1/y) := by
  have hp : 0 < (1-a)*x+a*y := by
    rcases ha.eq_or_lt with h | h
    · subst a; simpa using hx
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) hx.le) (mul_pos h hy)
  field_simp
  nlinarith only [mul_nonneg (mul_nonneg ha (sub_nonneg.mpr hb)) (sq_nonneg (x-y))]

theorem update (r z w q c a : ℝ) (ha : 0 ≤ a)
    (hy : w ≤ c+q*(z-c)) (hr : r ≤ (1-a)*z+a*w) :
    r ≤ c+(1-a*(1-q))*(z-c) := by
  linarith [mul_le_mul_of_nonneg_left hy ha]

end RaySort
