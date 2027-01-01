import Mathlib

/-! Scalar and finite packing arguments for CLOCK_RAY_TARIFF.md. -/
namespace RayTariff

def Covers (S : ℝ) (v : ℕ → ℝ) : Prop :=
  -S ≤ v 0 ∧ v 15 ≤ S ∧
  ∀ i : ℕ, i < 15 → 1 + S/32 ≤ (63/64)*(v (i+1)-v i)

noncomputable def grid (i : ℕ) : ℝ := -10 + 4*(i:ℝ)/3

theorem corner (x y S : ℝ) :
    1 ≤ (63/64*y - S/64) - (63/64*x + S/64) ↔
    1 + S/32 ≤ (63/64)*(y-x) := by constructor <;> intro h <;> linarith

theorem chain {S : ℝ} {v : ℕ → ℝ} (h : Covers S v)
    (i n : ℕ) (hn : i+n ≤ 15) :
    n*(1 + S/32) ≤ (63/64)*(v (i+n)-v i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Nat.add_assoc i n 1, Nat.cast_succ]
    linarith [ih (by omega), h.2.2 (i+n) (by omega)]

theorem span {S : ℝ} {v : ℕ → ℝ} (h : Covers S v) : 10 ≤ S := by
  have hh := chain h 0 15 (by decide)
  norm_num at hh
  linarith [h.1, h.2.1]

theorem close_grid {S : ℝ} {v : ℕ → ℝ} (h : Covers S v)
    (i : ℕ) (hi : i ≤ 15) : |v i - grid i| ≤ S - 10 := by
  have a := chain h 0 i (by omega)
  have b := chain h i (15-i) (by omega)
  rw [zero_add] at a
  rw [Nat.add_sub_of_le hi, Nat.cast_sub hi] at b
  have e := span h
  have hi' : (i:ℝ) ≤ 15 := by exact_mod_cast hi
  norm_num at b
  unfold grid
  rw [abs_le]
  constructor
  · nlinarith [h.1, mul_nonneg (Nat.cast_nonneg (α := ℝ) i) (sub_nonneg.mpr e)]
  · nlinarith [h.2.1, mul_nonneg (sub_nonneg.mpr hi') (sub_nonneg.mpr e)]

theorem rigid {v : ℕ → ℝ} (h : Covers 10 v) (i : ℕ) (hi : i ≤ 15) :
    v i = grid i := by
  have a := close_grid h i hi
  rw [sub_self, abs_nonpos_iff, sub_eq_zero] at a
  exact a

theorem return_error (S x y : ℝ) (i j : ℕ)
    (hx : |x - grid i| ≤ S-10) (hy : |y - grid j| ≤ S-10) :
    |2*(x-y)*(3*Real.pi/4) - 2*Real.pi*((i:ℝ)-j)| ≤ 3*Real.pi*(S-10) := by
  have he : 2*(x-y)*(3*Real.pi/4) - 2*Real.pi*((i:ℝ)-j) =
      3*Real.pi/2*((x-grid i)-(y-grid j)) := by unfold grid; ring
  rw [he, abs_mul, abs_of_pos (by positivity : 0 < 3*Real.pi/2)]
  have h := abs_sub (x-grid i) (y-grid j)
  calc
    _ ≤ 3*Real.pi/2*((S-10)+(S-10)) :=
        mul_le_mul_of_nonneg_left (h.trans (add_le_add hx hy)) (by positivity)
    _ = _ := by ring

theorem full_cost (S D p k : ℝ) (hs : 10 ≤ S) (hp : 0 < p) (hk : 4 ≤ k)
    (hD : S^2+k*p ≤ D) : 100+4*p ≤ D := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hk) hp.le]

theorem unique_width (S D p k : ℝ) (hs : 10 ≤ S) (hp : 0 < p)
    (hD : S^2+k*p ≤ D) (hb : D < 100+5*p) : k < 5 := by
  by_contra! ht
  nlinarith [mul_nonneg (sub_nonneg.mpr ht) hp.le]

-- In half-gap units let m be the lightest arm, w the sum of the rest.
-- Their total is at least 15 and the rest must cover at least 14.
theorem lightest (m w k : ℝ) (hk : 4 ≤ k) (ht : k ≤ 15)
    (h : 15 ≤ m+w) (hw : 14 ≤ w) :
    (k-1)+196 ≤ (k-1)*m^2+w^2 := by
  have h1 := mul_nonneg (by linarith : 0 ≤ k-1) (sq_nonneg (m-1))
  have h2 := mul_nonneg (by linarith : 0 ≤ k-1) (sub_nonneg.mpr h)
  have h3 := mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr hw)
  nlinarith [sq_nonneg (w-14)]

theorem equal_inputs (m w k D : ℝ) (hk : 4 ≤ k) (ht : k ≤ 15)
    (h : 15 ≤ m+w) (hw : 14 ≤ w)
    (hD : 4*k*((k-1)*m^2+w^2) ≤ 9*(k-1)*D) :
    4*(15-k)^2 ≤ 9*(k-1)*(D-100) := by
  have a := mul_le_mul_of_nonneg_left (lightest m w k hk ht h hw)
    (show 0 ≤ k by linarith)
  linarith

theorem low_price (k D p : ℝ) (hk : 4 ≤ k) (ht : k ≤ 14)
    (hp : p < 4/117) (hd : 4*(15-k)^2 ≤ 9*(k-1)*(D-100)) :
    100+15*p < D+k*p := by
  have a : 9*(k-1)*p < 4*(15-k) := by
    nlinarith [mul_pos (show 0 < k-1 by linarith) (sub_pos.mpr hp)]
  have b := mul_lt_mul_of_pos_right a (show 0 < 15-k by linarith)
  by_contra! h
  have c := mul_le_mul_of_nonneg_left h (show 0 ≤ 9*(k-1) by linarith)
  linarith

theorem small_width_penalty (k D p : ℝ) (hk : 4 ≤ k) (ht : k ≤ 14)
    (hp : p = 1/32) (hd : 4*(15-k)^2 ≤ 9*(k-1)*(D-100)) :
    100+15*p+1/512 < D+k*p := by
  have a := low_price k D (p+1/512) hk ht (by linarith) hd
  linarith

theorem price_switch (p : ℝ) (hp : p < 460/99) :
    (100:ℝ) + 15*p < 340*(4/9) + 4*p := by linarith

theorem nonbinary_gap (S : ℝ) (h : S^2 ≤ 101) :
    (63/64)*(2*S/16) - S/32 < 1 := by
  nlinarith [sq_nonneg (S-10)]

theorem two_allocations :
    (100:ℝ) + 4*6 < 125 ∧ (125:ℝ) < 100 + 5*6 ∧ (16:ℝ)*6 < 125 := by
  norm_num

theorem square_sum (a b c d : ℝ)
    (ha : a = 2/3) (hb : b = 4/3) (hc : c = 8/3) (hd : d = 16/3) :
    4*(a^2+b^2+c^2+d^2) = 1360/9 := by
  subst a; subst b; subst c; subst d
  norm_num

theorem dilute (D p k S : ℝ) (h : D ≤ 125) (ha : S^2+k*p ≤ D)
    (hp : p = 6) (hk : 4 ≤ k) : S^2 ≤ 101 := by
  subst p
  linarith

theorem fixed_share (p q r : ℝ) (hp : 0 < p) (hq : 0 < q)
    (h : p+q = 1) (hr : 0 ≤ r) (hl : r < 1) : p < p/(p+r*q) := by
  rw [lt_div_iff₀ (by positivity : 0 < p+r*q)]
  have hh : p+r*q < 1 := by nlinarith
  exact (mul_lt_of_lt_one_right hp hh)

end RayTariff
