import Mathlib

/- Scalar estimates and an actual relative-phase decoder for three rings.
   ODE bounds and the wave-encounter limit are in CLOCK_RAY_IMPRINT.md. -/
namespace RayImprint
open Complex
open scoped ComplexConjugate
noncomputable section

theorem stay (s η : ℝ) (ht : s ≤ 1/200) (he : η ≤ 1/100000) :
    η+19*s < 1/10 ∧ η+2*s < 1/10 := by constructor <;> linarith

theorem drift (s η : ℝ) (ht : 0 ≤ s) (he : 0 ≤ η) :
    33/10*(21*s+2*η)+19/4*(2*s+η) ≤ 80*s+12*η := by linarith

theorem receiver (s η : ℝ) (hl : 1/400 ≤ s) (ht : s ≤ 1/200)
    (he : η ≤ 1/100000) :
    η*(1+12*s)+40*s^2+s/25 ≤ s/4 := by
  nlinarith [mul_nonneg (show 0 ≤ 1/100000-η by linarith)
    (show 0 ≤ 1+12*s by linarith)]

theorem source (s η : ℝ) (ht : s ≤ 1/200) (he : η ≤ 1/100000) :
    η+19*s+s/25 ≤ 1/4 := by linarith

def symbol : Fin 4 → ℂ := ![1, I, -1, -I]

theorem unit (i : Fin 4) : ‖symbol i‖ = 1 := by
  fin_cases i <;> simp [symbol]

theorem apart (i j : Fin 4) (hne : i ≠ j) :
    7/5 ≤ ‖symbol i - symbol j‖ := by
  have h : 2 ≤ normSq (symbol i - symbol j) := by
    fin_cases i <;> fin_cases j <;>
      (first | contradiction | norm_num [symbol, normSq_apply])
  rw [normSq_eq_norm_sq] at h
  nlinarith [norm_nonneg (symbol i - symbol j)]

theorem productError (x y a b : ℂ) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hx : ‖x-a‖ ≤ 1/4) (hy : ‖y-b‖ ≤ 1/4) :
    ‖x*conj y-a*conj b‖ ≤ 9/16 := by
  have hk : ‖y‖ ≤ 5/4 := by
    have e := norm_add_le (y-b) b
    rw [sub_add_cancel] at e
    linarith
  rw [show x*conj y-a*conj b = (x-a)*conj y+a*conj (y-b) by rw [map_sub]; ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_conj, norm_conj, ha]
  nlinarith [mul_le_mul hx hk (norm_nonneg y) (by norm_num)]

def Reads (x y : ℂ) (i : Fin 4) : Prop :=
  ∀ j : Fin 4, j ≠ i → ‖x*conj y-symbol i‖ < ‖x*conj y-symbol j‖

theorem read (x y a : ℂ) (i : Fin 4) (ha : ‖a‖ = 1)
    (hx : ‖x-a*symbol i‖ ≤ 1/4) (hy : ‖y-a‖ ≤ 1/4) : Reads x y i := by
  have h := productError x y (a*symbol i) a (by rw [norm_mul,ha,unit,mul_one]) ha hx hy
  have e : a*symbol i*conj a = symbol i := by
    rw [mul_comm a, mul_assoc, mul_conj, normSq_eq_norm_sq, ha]
    simp
  rw [e] at h
  intro j hj
  have k := dist_triangle (symbol i) (x*conj y) (symbol j)
  rw [dist_comm (symbol i) (x*conj y)] at k
  simp only [dist_eq_norm] at k
  linarith [apart i j (Ne.symm hj)]

theorem unique (x y : ℂ) (i j : Fin 4) (hi : Reads x y i) (hj : Reads x y j) :
    i = j := by
  by_contra h
  exact (hi j (Ne.symm h)).not_ge (hj i h).le

theorem threeCopies {m : ℕ} (word : Fin m → Fin 4)
    (a y : Fin 3 → ℂ) (x : Fin 3 → Fin m → ℂ)
    (ha : ∀ k, ‖a k‖ = 1) (hy : ∀ k, ‖y k-a k‖ ≤ 1/4)
    (hx : ∀ k j, ‖x k j-a k*symbol (word j)‖ ≤ 1/4) :
    ∀ k j b, Reads (x k j) (y k) b ↔ b = word j := by
  intro k j b
  have h := read _ _ _ _ (ha k) (hx k j) (hy k)
  exact ⟨fun r => unique _ _ _ _ r h, fun e => e.symm ▸ h⟩

theorem countWords (m : ℕ) : Fintype.card (Fin m → Fin 4) = 4^m := by
  simp

theorem unitError (x a : ℂ) (ha : ‖a‖ = 1) (hx : x ≠ 0) :
    ‖x / (‖x‖ : ℂ) - a‖ ≤ 2*‖x-a‖ := by
  have ht : (‖x‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hx
  have he : ‖x / (‖x‖ : ℂ) - x‖ = |‖x‖-1| := by
    rw [show x / (‖x‖ : ℂ) - x = (x / (‖x‖ : ℂ))*(1-(‖x‖ : ℂ)) by field_simp]
    rw [norm_mul, norm_div, norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr hx), one_mul, ← ofReal_one, ← ofReal_sub,
      norm_real, Real.norm_eq_abs, abs_sub_comm]
  have j := abs_norm_sub_norm_le x a
  rw [ha] at j
  have l := dist_triangle (x / (‖x‖ : ℂ)) x a
  simp only [dist_eq_norm] at l
  linarith

theorem collective {ι : Type} (x y : ι → ℂ) (e : ℝ)
    (hx : ∀ j, ‖x j‖ = 1) (hy : ∀ j, ‖y j‖ = 1)
    (h : ∀ j, ‖x j - y j‖ ≤ e) (S : Finset ι) :
    ‖S.prod x - S.prod y‖ ≤ S.card * e := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    have hr : ‖S.prod y‖ = 1 := by simp [norm_prod,hy]
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.card_insert_of_notMem hi]
    rw [show x i * S.prod x - y i * S.prod y =
      x i * (S.prod x - S.prod y) + (x i - y i)*S.prod y by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul,hx,hr,Nat.cast_add,Nat.cast_one]
    linarith [h i]

theorem imprint (s η n : ℝ) (hn : 4 ≤ n) (hs : 0 < s)
    (hk : n*s ≤ 1/1000) (he : η ≤ s^2) :
    η*(1+12*s)+40*s^2+s^2 ≤ 43*s^2 ∧
    η+19*s+s^2 ≤ 43*s ∧ n*(2*(43*s)) ≤ 1/10 := by
  have hu : s ≤ 1/12 := by nlinarith
  have hq : s^2 ≤ s := by nlinarith
  have ht : η*(1+12*s) ≤ 2*s^2 := by
    nlinarith [mul_le_mul_of_nonneg_right he (show 0 ≤ 1+12*s by linarith),
      mul_le_mul_of_nonneg_left hu (sq_nonneg s)]
  constructor
  · linarith
  constructor <;> linarith

theorem distinctRecords (a b x y : ℂ) (h : ‖a-b‖ = 2)
    (hx : ‖x-a‖ ≤ 1/10) (hy : ‖y-b‖ ≤ 1/10) : 9/5 ≤ ‖x-y‖ := by
  have e := dist_triangle a x b
  have k := dist_triangle x y b
  rw [dist_comm a x] at e
  simp only [dist_eq_norm] at e k
  linarith

theorem noDrift {ι : Type} (S : Finset ι) (w θ : ι → ℝ) (t : ℝ)
    (hw : S.sum w = 0) : (∑ i ∈ S, (θ i - t*w i)) = S.sum θ := by
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum,hw,mul_zero,sub_zero]

theorem noContraction (a b v : ℂ) (hv : ‖v‖ = 1) :
    ‖a*v-b*v‖ = ‖a-b‖ := by rw [← sub_mul,norm_mul,hv,mul_one]

end
end RayImprint
