import ActionAperture
namespace ActionBit
open Real ActionAperture Finset

theorem alternatingUpper (r : ℝ) (n : ℕ) (hr : 0 ≤ r) (ht : r ≤ 1) :
    2*alt n r - n ≤ (n:ℝ)*((1-r)/(1+r)) + 1 := by
  have b : -1 ≤ (-r)^n := by
    have h : |(-r)^n| ≤ 1 := by
      rw [abs_pow, abs_neg, abs_of_nonneg hr]
      exact pow_le_one₀ hr ht
    exact (abs_le.mp h).1
  have e := altForm r n
  apply le_of_mul_le_mul_left _ (show 0 < (1+r)^2 by positivity)
  rw [mul_add, show (1+r)^2*((n:ℝ)*((1-r)/(1+r))) = (1+r)*n*(1-r) by field_simp]
  linarith [mul_le_mul_of_nonneg_left b hr, sq_nonneg (1-r)]

theorem tangent (x : ℝ) (hx : 0 ≤ x) :
    (1-exp (-x))/(1+exp (-x)) ≤ x/2 := by
  let f := fun t : ℝ => t*(1+exp (-t)) - 2*(1-exp (-t))
  have h (t : ℝ) : HasDerivAt f (1-(1+t)*exp (-t)) t := by
    have d := (hasDerivAt_id' t).neg.exp
    unfold f
    convert ((hasDerivAt_id' t).mul (d.const_add 1)).sub ((d.const_sub 1).const_mul 2) using 1
    simp only [Pi.neg_apply]
    ring
  have mon : Monotone f := by
    apply monotone_of_hasDerivAt_nonneg h
    intro t
    change 0 ≤ 1-(1+t)*exp (-t)
    rw [exp_neg, ← div_eq_mul_inv, sub_nonneg, div_le_one (exp_pos _)]
    linarith [add_one_le_exp t]
  have e := mon hx
  simp [f] at e
  rw [div_le_iff₀ (by positivity)]
  linarith

theorem finite (p q n K ε : ℝ) (hn : 0 < n)
    (target : K ≤ n*(q/2)+1)
    (test : n*(2*p*(1-p)) ≤ K + n*(n-1)*ε) :
    2*p*(1-p) ≤ q/2+1/n+(n-1)*ε := by
  apply le_of_mul_le_mul_left _ hn
  rw [mul_add, mul_add, mul_one_div_cancel hn.ne']
  linarith

theorem limiting (p q : ℝ)
    (h : ∀ n : ℕ, 0 < n → 2*p*(1-p) ≤ q/2+1/(n:ℝ)) :
    2*p*(1-p) ≤ q/2 := by
  by_contra! bad
  obtain ⟨n,hn⟩ := exists_nat_gt (1/(2*p*(1-p)-q/2))
  have pos := sub_pos.mpr bad
  have ne : 0 < (n:ℝ) := lt_trans (by positivity) hn
  have e := h n (by exact_mod_cast ne)
  rw [div_lt_iff₀ pos] at hn
  have z : 2*p*(1-p)-q/2 ≤ 1/(n:ℝ) := by linarith
  rw [le_div_iff₀ ne] at z
  linarith

theorem upper (p q : ℝ) (hp : 0 ≤ p) (half : p ≤ 1/2)
    (h : 2*p*(1-p) ≤ q/2) : p ≤ q/4+q^2/4 := by
  have b : p ≤ q/2 := by nlinarith
  nlinarith [mul_nonneg (sub_nonneg.mpr b) (show 0 ≤ q/2+p by linarith)]

theorem floorMass (r f : ℝ) (hr : 0 ≤ r) (ht : r < 1) (hf : -1 ≤ f) (hg : f ≤ 1) :
    (1-r)/2 ≤ (1-r^2)/(1-2*r*f+r^2) := by
  have b : 0 < 1-2*r*f+r^2 := by
    nlinarith [mul_le_mul_of_nonneg_left hg hr, sq_pos_of_pos (sub_pos.mpr ht)]
  rw [le_div_iff₀ b]
  have v : 1-2*r*f+r^2 ≤ (1+r)^2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left v (sub_nonneg.mpr ht.le),
    mul_nonneg (sq_nonneg (1-r)) (show 0 ≤ 1+r by linarith)]

theorem lower (s q : ℝ) (hs : 1 ≤ s) (e : s^2 = 1+q) :
    q/4-q^2/4 ≤ (1-1/s)/2 := by
  have t : q=s^2-1 := by linarith
  rw [t]
  have pos : 0 < s := by linarith
  field_simp
  nlinarith [mul_nonneg (sq_nonneg (s-1)) (show 0 ≤ s^3+2*s^2-2 by
    nlinarith [show 0 ≤ s^3 by positivity])]

theorem fair (s : ℝ) (hs : 4 ≤ s) : 1/2 ≤ 1-2/s := by
  rw [le_sub_comm, div_le_iff₀ (by linarith : 0 < s)]
  linarith

theorem floorLarge (r : ℝ) (hr : 0 ≤ r) :
    1-2*r ≤ (1-r)/(1+r) := by
  rw [le_div_iff₀ (by positivity)]
  nlinarith

theorem uniformSplit (n : ℕ) (p : ℝ) (hn : 0 < n)
    (hp : 0 < p) : 0 < (n:ℝ)*(p/n)^2 ∧ (n:ℝ)*(p/n)^2 = p^2/n := by
  constructor
  · positivity
  · field_simp

theorem entropy (n : ℕ) (p : ℝ) (hn : 0 < n) (hp : 0 < p) :
    -((n:ℝ)*(p/n)*log (p/n)) = -p*log p+p*log n := by
  rw [log_div hp.ne' (by positivity), mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)]
  ring

theorem weakest (p q : ℝ) (h : 2*p*(1-p) ≤ q/2) (b : p = 1/2) : 1 ≤ q := by
  rw [b] at h
  linarith

theorem separate (x : ℕ → ℝ) (L : ℝ) (n : ℕ)
    (gap : ∀ i < n, sqrt 2 ≤ L*(x (i+1)-x i)) :
    n*sqrt 2 ≤ L*(x n-x 0) := by
  have h := sum_le_sum (s := range n) (fun i hi => gap i (mem_range.mp hi))
  rwa [sum_const, card_range, nsmul_eq_mul, ← mul_sum, sum_range_sub] at h

theorem shell (span L Δ h : ℝ) (n : ℕ) (hl : 0 ≤ L) (hh : 0 < h)
    (pack : n*sqrt 2 ≤ L*span) (schedule : 3*sqrt 3*span*h ≤ Δ^2) :
    3*sqrt 3*h*(n*sqrt 2) ≤ L*Δ^2 := by
  calc
    _ ≤ 3*sqrt 3*h*(L*span) := by gcongr
    _ = L*(3*sqrt 3*span*h) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left schedule hl

theorem floorTangent (r b : ℝ) (hr : 0 ≤ r) (hb : 0 ≤ b) :
    (1-b)/(1+b)-2*(r-b)/(1+b)^2 ≤ (1-r)/(1+r) := by
  field_simp
  nlinarith [sq_nonneg (r-b)]

theorem fairEight (b : ℝ) (hb : 0 ≤ b) (small : b ≤ 1/3) :
    1/2 ≤ (1-b)/(1+b) := by
  rw [le_div_iff₀ (by positivity)]
  linarith

end ActionBit
