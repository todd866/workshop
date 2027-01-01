import Mathlib

/-! RayPolar. Energy races between candidate phase couplings.
The wiring model and the reduction to these signals are in CLOCK_RAY_POLAR.md. -/
namespace RayPolar

open MeasureTheory Set Real

noncomputable def credit (p : ℝ → ℝ) (t : ℝ) :=
  ∫ x in (0:ℝ)..t, (Real.cos (p x))^2

theorem pointwise (e : ℝ) (h : |e| ≤ 13/50) :
    2331/2500 ≤ (Real.cos e)^2 := by
  have he : e^2 ≤ (13/50:ℝ)^2 := by
    rw [sq_le_sq]
    exact h.trans (le_abs_self _)
  nlinarith [Real.sin_sq_le_sq (x := e), Real.sin_sq_add_cos_sq e]

theorem perturb (a e : ℝ) (h : |e| ≤ 13/50) :
    (Real.cos (a+e))^2 ≤ (Real.cos a)^2 + 13/50 := by
  have hp := (le_abs_self _).trans (Real.abs_cos_sub_cos_le (2*(a+e)) (2*a))
  rw [show 2*(a+e)-2*a = 2*e by ring, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)] at hp
  linarith [Real.cos_two_mul (a+e), Real.cos_two_mul a]

theorem win (T : ℝ) (ht : 0 < T) (e : ℝ → ℝ) (hc : Continuous e)
    (he : ∀ t ∈ Icc (0:ℝ) T, |e t| ≤ 13/50) :
    173/200*T < credit e (19/20*T) := by
  have hu : 0 ≤ 19/20*T := by positivity
  have hm := intervalIntegral.integral_mono_on (μ := volume) hu
    (intervalIntegrable_const (c := (2331/2500:ℝ)))
    (((Real.continuous_cos.comp hc).pow 2).intervalIntegrable _ _)
    (fun x hx => pointwise (e x) (he x ⟨hx.1, hx.2.trans (by linarith)⟩))
  rw [intervalIntegral.integral_const, smul_eq_mul] at hm
  simp only [Pi.pow_apply, Function.comp_apply] at hm
  unfold credit
  linarith

theorem lose (T v b : ℝ) (ht : 0 < T) (hv : 8 ≤ v*T)
    (e : ℝ → ℝ) (hc : Continuous e)
    (he : ∀ t ∈ Icc (0:ℝ) T, |e t| ≤ 13/50) :
    credit (fun x => b+v*x+e x) T < 173/200*T := by
  have hp : 0 < v := pos_of_mul_pos_left (by linarith : 0 < v*T) ht.le
  let f := fun x : ℝ => 19/25*x + Real.sin (2*(b+v*x))/(4*v)
  let g := fun x : ℝ => (Real.cos (b+v*x))^2 + 13/50
  have hd : ∀ x ∈ uIcc (0:ℝ) T, HasDerivAt f (g x) x := by
    intro x _
    have h := ((hasDerivAt_id' x).const_mul (19/25:ℝ)).add
      ((((((hasDerivAt_id' x).const_mul v).const_add b).const_mul 2).sin).div_const (4*v))
    have hne := hp.ne'
    unfold f g
    convert h using 1
    rw [Real.cos_two_mul]
    field_simp
    ring
  have hg : Continuous g := by unfold g; fun_prop
  have hf : Continuous (fun x => (Real.cos (b+v*x+e x))^2) := by fun_prop
  have hm := intervalIntegral.integral_mono_on (μ := volume) ht.le
    (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)
    (fun x hx => perturb (b+v*x) (e x) (he x hx))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hg.intervalIntegrable _ _)] at hm
  unfold credit
  refine lt_of_le_of_lt hm ?_
  unfold f
  rw [mul_zero, mul_zero, add_zero]
  have hi : (Real.sin (2*(b+v*T))-Real.sin (2*b))/(4*v) < 21/200*T := by
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [Real.sin_le_one (2*(b+v*T)), Real.neg_one_le_sin (2*b)]
  rw [sub_div] at hi
  linarith

theorem lose_signed (T v b : ℝ) (ht : 0 < T) (hv : 8 ≤ |v| * T)
    (e : ℝ → ℝ) (hc : Continuous e)
    (he : ∀ t ∈ Icc (0:ℝ) T, |e t| ≤ 13/50) :
    credit (fun x => b+v*x+e x) T < 173/200*T := by
  rcases le_total 0 v with h | h
  · rw [abs_of_nonneg h] at hv
    exact lose T v b ht hv e hc he
  rw [abs_of_nonpos h] at hv
  have hn := lose T (-v) (-b) ht hv (fun t => -e t) hc.neg
    (fun t ht' => by simpa using he t ht')
  have heq : (fun x => -b + -v*x + -e x) = (fun x => -(b+v*x+e x)) := by
    funext x
    ring
  rw [heq] at hn
  simpa only [credit, Real.cos_neg] using hn

theorem channel (y a dy da k : ℝ) :
    (dy - k/17) - ((dy - k/17)-(da+16*k/17))/17 = (16*dy+da)/17 ∧
    (y-(y-a)/17) - (16/17)*(y-a) = a := by constructor <;> ring

theorem residual (u v noise s : ℝ) (hu : |u| ≤ 1/4) (hv : |v| ≤ 1/4)
    (hn : |noise| ≤ 1/100) (hs : s = 1 ∨ s = -1) :
    |u/17 + s*16*v/17 + noise| ≤ 13/50 := by
  rw [abs_le] at hu hv hn ⊢
  rcases hs with h | h <;> subst s <;> constructor <;> linarith

theorem other_sign (v : ℝ) (h : 2 ≤ |v|) : 4 ≤ |v - -v| := by
  rw [show v - -v = 2*v by ring, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith

theorem early_power (t pre after : ℝ) (hp : pre ≤ 1) (ha : after ≤ t)
    (hf : 3 ≤ pre+after) : 2 ≤ t := by linarith

theorem third_spring (B gap : ℝ) (hb : 0 < B) (hg : 1 ≤ |gap|) :
    B ≤ (4*B)/4*gap^2 := by
  have hi : 1 ≤ gap^2 := by nlinarith [sq_abs gap]
  nlinarith [mul_le_mul_of_nonneg_left hi hb.le]

theorem pilot_price (B : ℝ) :
    512 * 4 * (B/2048) = B ∧ (173/200*2)*(B/2048) = 173*B/204800 := by
  constructor <;> ring

theorem midpoint (a b t T ε : ℝ) (ht : t ∈ Icc 0 T)
    (h : |a-b| * T ≤ 2*ε) :
    |a*t-(a+b)/2*t| ≤ ε ∧ |b*t-(a+b)/2*t| ≤ ε := by
  have hu := (mul_le_mul_of_nonneg_left ht.2 (abs_nonneg (a-b))).trans h
  rw [show a*t-(a+b)/2*t = (a-b)*t/2 by ring,
      show b*t-(a+b)/2*t = -((a-b)*t/2) by ring, abs_neg,
      abs_div, abs_mul, abs_of_nonneg ht.1, abs_of_pos (by norm_num : (0:ℝ)<2)]
  constructor <;> linarith

theorem packing (n : ℕ) (r : ℕ → ℝ) (T ε : ℝ) (hn : 0 < n)
    (h : ∀ i < n, 2*ε < (r (i+1)-r i)*T) :
    2*ε*n < (r n-r 0)*T := by
  have hs := Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr hn.ne')
    (f := fun _ => 2*ε) (g := fun i => (r (i+1)-r i)*T)
    (fun i hi => h i (Finset.mem_range.mp hi))
  rw [Finset.sum_const, Finset.card_range, ← Finset.sum_mul, Finset.sum_range_sub,
    nsmul_eq_mul, mul_comm (n:ℝ)] at hs
  exact hs

theorem compressed_lower (x : ℝ) (hu : x ≤ 1) (n : ℕ) :
    1 - n*x ≤ (1-x)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ]
    have h := mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr hu)
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sq_nonneg x)]

theorem compressed_upper (x : ℝ) (hu : x ≤ 1) (n : ℕ) :
    (1-x)^n * (1 + n*x) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, mul_assoc]
    have h : (1-x)*(1+((n:ℝ)+1)*x) ≤ 1+n*x := by
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sq_nonneg x), sq_nonneg x]
    exact (mul_le_mul_of_nonneg_left h (pow_nonneg (sub_nonneg.mpr hu) n)).trans ih

theorem sparse_success (x : ℝ) (hu : x ≤ 1) (n : ℕ)
    (h : n*x ≤ 1/10) : 9/10 ≤ (1-x)^n := by
  linarith [compressed_lower x hu n]

theorem crowded_failure (x : ℝ) (hu : x ≤ 1) (n : ℕ)
    (h : 1 ≤ n*x) : (1+(1-x)^n)/2 ≤ 3/4 := by
  have hb := compressed_upper x hu n
  have hn := pow_nonneg (sub_nonneg.mpr hu) n
  nlinarith

end RayPolar
