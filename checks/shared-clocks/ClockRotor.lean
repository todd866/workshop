import Mathlib
namespace ClockRotor
open Real

theorem gap_ratio (p q : ℕ) (hp : 0 < (p : ℝ)) (hq : 0 < (q : ℝ))
    (h : (q : ℝ)*(√2-1) = p*(√3-√2)) : False := by
  have eq : ((p:ℝ)+q)*√2 = q+p*√3 := by linarith
  have e := congrArg (fun x : ℝ => x^2) eq
  change (((p:ℝ)+q)*√2)^2 = ((q:ℝ)+p*√3)^2 at e
  rw [mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), add_sq, add_sq, mul_pow,
    Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)] at e
  have hi : Irrational (√3) := by simpa using (Nat.prime_three.irrational_sqrt)
  apply hi
  refine ⟨(2*((p:ℚ)+q)^2-q^2-3*p^2)/(2*p*q), ?_⟩
  push_cast
  field_simp
  linarith

theorem arc (x a b : ℝ) (ha : x*a = sin x) (hb : x*b = 1-cos x)
    (hx : 0 < x) : x*(a^2+b^2) = 2*b := by
  have h : cos x = 1-x*b := by linarith
  have hs := sin_sq_add_cos_sq x
  rw [← ha, h] at hs
  apply mul_left_cancel₀ hx.ne'
  linarith

theorem same_mean (x y a b : ℝ) (hne : x ≠ y)
    (h : x*(a^2+b^2) = 2*b) (k : y*(a^2+b^2) = 2*b) :
    a = 0 ∧ b = 0 := by
  have e := (mul_eq_zero.mp (show (x-y)*(a^2+b^2) = 0 by linarith)).resolve_left
    (sub_ne_zero.mpr hne)
  constructor <;> nlinarith [sq_nonneg a, sq_nonneg b]

theorem negative_minor (x y : ℝ) (h : x ≠ 0 ∨ y ≠ 0) :
    0*1 - (x^2+y^2)/2 < 0 := by
  rcases h with h | h
  · nlinarith [sq_pos_of_ne_zero h, sq_nonneg y]
  · nlinarith [sq_pos_of_ne_zero h, sq_nonneg x]

theorem leakage (a b e : ℝ) (ha : a ≤ b + 2*e) (hb : b ≤ 2*e) :
    a ≤ 4*e := by linarith
theorem turn (x : ℝ) (hx : 0 < x) (h : cos x = 1) :
    ∃ p : ℕ, 0 < (p : ℝ) ∧ (p : ℝ)*(2*π) = x := by
  obtain ⟨p, he⟩ := (Real.cos_eq_one_iff x).mp h
  have hp : 0 < (p : ℝ) := pos_of_mul_pos_left (he.symm ▸ hx) (by positivity : 0 ≤ 2*π)
  have hn : 0 ≤ p := by exact_mod_cast hp.le
  have hc : (p.toNat : ℝ) = p := by exact_mod_cast Int.toNat_of_nonneg hn
  exact ⟨p.toNat, hc.symm ▸ hp, by rw [hc, he]⟩

theorem no_window (t a b : ℝ) (ht : 0 < t)
    (h1 : t*(√2-1)*a = sin (t*(√2-1))) (h2 : t*(√2-1)*b = 1-cos (t*(√2-1)))
    (h3 : t*(√3-√2)*a = sin (t*(√3-√2))) (h4 : t*(√3-√2)*b = 1-cos (t*(√3-√2))) :
    False := by
  have e := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have f := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have i : 1.41 < √2 := by nlinarith [Real.sqrt_nonneg 2]
  have j : √3 < 1.74 := by nlinarith
  have k : √2 < √3 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hx := mul_pos ht (sub_pos.mpr (show 1 < √2 by linarith))
  have hy := mul_pos ht (sub_pos.mpr k)
  have ne : t*(√2-1) ≠ t*(√3-√2) := ne_of_gt (mul_lt_mul_of_pos_left (by linarith) ht)
  have hb := (same_mean _ _ _ _ ne (arc _ _ _ h1 h2 hx) (arc _ _ _ h3 h4 hy)).2
  rw [hb, mul_zero] at h2 h4
  obtain ⟨p,hp,ep⟩ := turn _ hx (by linarith)
  obtain ⟨q,hq,eq⟩ := turn _ hy (by linarith)
  apply gap_ratio p q hp hq
  apply mul_right_cancel₀ (show (2:ℝ)*π ≠ 0 by positivity)
  linear_combination (√2-1)*eq - (√3-√2)*ep
end ClockRotor
#print axioms ClockRotor.no_window
#print axioms ClockRotor.gap_ratio
#print axioms ClockRotor.arc
#print axioms ClockRotor.same_mean
#print axioms ClockRotor.negative_minor
#print axioms ClockRotor.leakage
