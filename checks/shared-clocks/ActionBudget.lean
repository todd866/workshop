import Mathlib

namespace ActionBudget

-- B per pair, n attempts of energy E, g useful fraction, L reset cost.
noncomputable def score (n : ℕ) (E g L : ℝ) : ℝ := n * max 0 (g - L/E)

theorem rescale (n : ℕ) (E g L c : ℝ) (hc : 0 < c) :
    score n (c*E) g (c*L) = score n E g L := by
  unfold score
  rw [mul_div_mul_left _ _ hc.ne']

theorem slack (n : ℕ) (B E g L : ℝ) (he : 0 < E) (h : L/E ≤ g) :
    B*g^2 - 4*L*score n E g L =
      (B-n*E)*g^2 + n*(g*E-2*L)^2/E := by
  unfold score
  rw [max_eq_right (sub_nonneg.mpr h)]
  field_simp
  ring

theorem ceiling (n : ℕ) (B E g L : ℝ) (he : 0 < E) (hb : (n:ℝ)*E ≤ B) :
    4*L*score n E g L ≤ B*g^2 := by
  have hB : 0 ≤ B := le_trans (by positivity) hb
  rcases le_total (L/E) g with h|h
  · apply sub_nonneg.mp
    rw [slack n B E g L he h]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hb) (sq_nonneg _)) (by positivity)
  · simp only [score, max_eq_left (sub_nonpos.mpr h), mul_zero]
    positivity

theorem matched (n : ℕ) (L : ℝ) (hl : 0 < L) :
    4*L*score n (2*L) 1 L = (n:ℝ)*(2*L) := by
  have h : L/(2*L) = 1/2 := by field_simp
  unfold score
  rw [h, max_eq_right (by norm_num : (0:ℝ) ≤ 1-1/2)]
  ring

-- Exact integer optimum on the positive branch.
theorem fullSpend (n : ℕ) (B E g L : ℝ) (he : 0 < E) (hl : 0 ≤ L)
    (hg : g ≤ 1) (hb : (n:ℝ)*E ≤ B) (h : L/E ≤ g) :
    B*score n E g L ≤ n*(B-n*L) := by
  have hB : 0 ≤ B := le_trans (by positivity) hb
  unfold score
  rw [max_eq_right (sub_nonneg.mpr h), mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [mul_sub, ← mul_div_assoc]
  have h' : (n:ℝ)*L ≤ B*L/E := by
    apply (le_div_iff₀ he).mpr
    nlinarith [mul_le_mul_of_nonneg_right hb hl]
  linarith [mul_le_mul_of_nonneg_left hg hB]

theorem nearest (n k : ℕ) (B L : ℝ) (hl : 0 ≤ L)
    (lo : (2*(k:ℝ)-1)*L ≤ B) (hi : B ≤ (2*(k:ℝ)+1)*L) :
    (n:ℝ)*(B-n*L) ≤ k*(B-k*L) := by
  rcases lt_trichotomy n k with h|rfl|h
  · have hn : (n:ℝ)+1 ≤ k := by exact_mod_cast h
    have ht : ((n:ℝ)+k)*L ≤ B := by
      exact le_trans (mul_le_mul_of_nonneg_right (by linarith) hl) lo
    nlinarith [mul_nonneg (show (0:ℝ) ≤ k-n by linarith) (sub_nonneg.mpr ht)]
  · exact le_rfl
  · have hn : (k:ℝ)+1 ≤ n := by exact_mod_cast h
    have ht : B ≤ ((n:ℝ)+k)*L := by
      exact le_trans hi (mul_le_mul_of_nonneg_right (by linarith) hl)
    nlinarith [mul_nonneg (show (0:ℝ) ≤ n-k by linarith) (sub_nonneg.mpr ht)]

theorem tie : score 4 (9/4) 1 1 = score 5 (9/5) 1 1 := by
  norm_num [score]

theorem energyControl (n : ℕ) (B E g L : ℝ) (he : 0 < E) (hl : 0 ≤ L)
    (hg : g ≤ 1) (hn : 1 ≤ n) (hb : (n:ℝ)*E ≤ B) :
    (n:ℝ)*(g*E-L) ≤ B-L := by
  have h : (1:ℝ) ≤ n := by exact_mod_cast hn
  nlinarith [mul_le_mul_of_nonneg_left (mul_le_of_le_one_left he.le hg)
    (Nat.cast_nonneg (α := ℝ) n), mul_le_mul_of_nonneg_right h hl]

theorem frequency (ω J L : ℝ) (hw : 0 < ω) :
    2*ω*J = 2*L ↔ J = L/ω := by
  rw [eq_div_iff hw.ne']
  constructor <;> intro h <;> nlinarith

theorem noUniversal (u v J L : ℝ) (hl : 0 < L) (hu : u*J = L) (hv : v*J = L) :
    u = v := by
  have hj : J ≠ 0 := by intro h; rw [h, mul_zero] at hu; linarith
  exact mul_right_cancel₀ hj (hu.trans hv.symm)

theorem gain (x y a b : ℝ) (hx : 0 < x) (hy : 0 < y)
    (ht : 0 < x*a+y*b) :
    x/(x+y) < x*a/(x*a+y*b) ↔ b < a := by
  rw [div_lt_div_iff₀ (by positivity) ht]
  constructor
  · intro h
    by_contra! h'
    nlinarith [mul_le_mul_of_nonneg_left h' (show 0 ≤ x*y by positivity)]
  · intro h
    nlinarith [mul_lt_mul_of_pos_left h (show 0 < x*y by positivity)]

theorem optimalEnergy (n : ℕ) (B E L : ℝ) (he : 0 < E)
    (hB : 0 < B) (hb : (n:ℝ)*E ≤ B) (hit : 4*L*score n E 1 L = B) :
    E = 2*L := by
  have hn : 0 < (n:ℝ) := by
    by_contra! h
    have hz := le_antisymm h (Nat.cast_nonneg (α := ℝ) n)
    unfold score at hit
    rw [hz, zero_mul, mul_zero] at hit
    linarith
  rcases le_total (L/E) 1 with h|h
  · have hs := slack n B E 1 L he h
    rw [hit, one_pow, mul_one, mul_one, one_mul] at hs
    by_contra hh
    have hp : 0 < (n:ℝ)*(E-2*L)^2/E :=
      div_pos (mul_pos hn (sq_pos_of_ne_zero (sub_ne_zero.mpr hh))) he
    linarith
  · simp only [score, max_eq_left (sub_nonpos.mpr h), mul_zero] at hit
    linarith

-- Relative expected descendants across two groups when migration is off.
theorem nested (w a total : ℝ) (hw : 0 < w) :
    w/total * (a/w) = a/total := by
  by_cases h : total = 0
  · simp [h]
  field_simp
end ActionBudget
