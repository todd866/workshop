import Mathlib
namespace ActionDrift

-- For a fixed sign tape, undo both the free phase and the disturbance.
theorem undo (phase step kick : ℝ) :
    phase + step + kick - kick - step = phase := by ring

theorem secondMoment (x a : ℝ) :
    ((x+a)^2+(x-a)^2)/2 = x^2+a^2 := by ring

theorem redshift (N w E D t : ℝ) (hn : 0 < N) :
    (N*w*t)*((D/N)/E) = D*t*w/E := by
  rw [div_right_comm D N E]
  field_simp

theorem reliable (w E D t : ℝ) (hw : 0 < w) (he : 0 < E) :
    D*t*w/E ≤ 1 ↔ D*t ≤ E/w := by
  rw [div_le_iff₀ he, one_mul, le_div_iff₀ hw]

noncomputable def credit (p x y : ℝ) :=
  p * min x y + (1-p) * ((x+y)/2)

theorem diagonal (p a : ℝ) : credit p a a = a := by
  unfold credit
  rw [min_self]
  ring

theorem budget (u v B L : ℝ) (hs : 0 < u+v) :
    u*((B-2*L)/(u+v))+v*((B-2*L)/(u+v))+2*L = B := by
  rw [← add_mul, mul_div_cancel₀ _ hs.ne']
  ring

theorem gap (u v p a x y : ℝ) (h : u*x+v*y = (u+v)*a) :
    2*(u+v)*(a-credit p x y) =
    p*(u+v)*|x-y| - (v-u)*(x-y) := by
  unfold credit
  rw [min_def]
  split
  next e =>
    rw [abs_of_nonpos (sub_nonpos.mpr e)]
    linear_combination -2*h
  next e =>
    rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge e))]
    linear_combination -2*h

theorem strict (u v p a x y : ℝ) (hs : 0 < u+v) (hu : u ≤ v)
    (hp : v-u < p*(u+v)) (h : u*x+v*y = (u+v)*a) (hn : x ≠ y) :
    credit p x y < credit p a a := by
  rw [diagonal]
  have z := mul_lt_mul_of_pos_right hp (abs_pos.mpr (sub_ne_zero.mpr hn))
  have w := mul_le_mul_of_nonneg_left (le_abs_self (x-y)) (sub_nonneg.mpr hu)
  have q : 0 < 2*(u+v)*(a-credit p x y) := by
    rw [gap u v p a x y h]
    linarith
  exact sub_pos.mp (pos_of_mul_pos_right q (by positivity))

theorem slowWins (u v p a x y : ℝ) (hs : 0 < u+v)
    (hp : p*(u+v) < v-u) (h : u*x+v*y = (u+v)*a) (hy : y < x) :
    credit p a a < credit p x y := by
  rw [diagonal]
  have e := gap u v p a x y h
  rw [abs_of_pos (sub_pos.mpr hy)] at e
  by_contra! hle
  have q := mul_nonneg (show 0 ≤ 2*(u+v) by positivity) (sub_nonneg.mpr hle)
  linarith [mul_lt_mul_of_pos_right hp (sub_pos.mpr hy)]

theorem tie (u v p a x y : ℝ) (hs : 0 < u+v)
    (hp : p*(u+v) = v-u) (h : u*x+v*y = (u+v)*a) (hy : y ≤ x) :
    credit p a a = credit p x y := by
  rw [diagonal]
  have e := gap u v p a x y h
  rw [abs_of_nonneg (sub_nonneg.mpr hy), hp, sub_self] at e
  exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (by positivity))

theorem grow (share a b : ℝ) (hz : 0 < share) (ho : share < 1)
    (hb : 0 ≤ b) (ha : b < a) :
    share < share*a/(share*a+(1-share)*b) := by
  have h : 0 < a := by linarith
  have r : 0 < 1-share := by linarith
  rw [lt_div_iff₀ (by positivity)]
  nlinarith [mul_pos (mul_pos hz r) (sub_pos.mpr ha)]

theorem unequalNoise (D F t : ℝ) (h : D < F) (ht : 0 < t) :
    D*t < F*t := mul_lt_mul_of_pos_right h ht

open Finset

-- w = conserved energy cost per unit action, normalised to sum one.
-- q = private reward weights, also normalised.
theorem manyGap {ι : Type} [Fintype ι] (w q x : ι → ℝ) (p m : ℝ)
    (hw : ∑ i, w i = 1) (hq : ∑ i, q i = 1) :
    (∑ i, w i*x i) - (p*m+(1-p)*(∑ i, q i*x i)) =
      ∑ i, (w i-(1-p)*q i)*(x i-m) := by
  simp_rw [sub_mul, mul_sub, mul_assoc]
  simp only [sum_sub_distrib, ← mul_sum, ← sum_mul, hw, hq]
  ring

theorem manyStrict {ι : Type} [Fintype ι] (w q x : ι → ℝ) (p m : ℝ)
    (hw : ∑ i, w i = 1) (hq : ∑ i, q i = 1)
    (cost : ∀ i, (1-p)*q i < w i) (low : ∀ i, m ≤ x i)
    (extra : ∃ i, m < x i) :
    p*m+(1-p)*(∑ i, q i*x i) < ∑ i, w i*x i := by
  apply sub_pos.mp
  rw [manyGap w q x p m hw hq]
  obtain ⟨j, hj⟩ := extra
  exact sum_pos' (fun i _ => mul_nonneg (sub_nonneg.mpr (cost i).le)
    (sub_nonneg.mpr (low i))) ⟨j, mem_univ j, mul_pos (sub_pos.mpr (cost j)) (sub_pos.mpr hj)⟩

theorem actionScale (B L u v c : ℝ) (_hc : 0 < c) :
    (B-2*L)/(c*u+c*v) = ((B-2*L)/(u+v))/c := by
  simp only [← mul_add, div_eq_mul_inv, mul_inv_rev]
  ring
end ActionDrift
