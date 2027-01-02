import ActionMark
namespace ActionOffset
open Real Finset

theorem symmetric (x a : ℝ) :
    (cos (x+a)+cos (x-a))/2 = cos x*cos a := by
  rw [cos_add, cos_sub]
  ring

theorem peak (y : ℝ) :
    sin ((y-2*π)/2)^2 = sin (y/2)^2 := by
  rw [show (y-2*π)/2 = y/2-π by ring, sin_sub_pi]
  ring

theorem nearZero (x K L loss e : ℝ) (small : |x| ≤ π)
    (hk : 0 ≤ K) (hl : loss ≤ L^2*x^2/2) (hp : 0 ≤ loss)
    (geo : K*sin (x/2)^2 ≤ 1) (he : |e| ≤ 2) :
    loss*K*e^2 ≤ 8*L^2*π^2 := by
  have h := ActionMark.point x π K L loss (by linarith [pi_pos]) small hk hl geo
  rw [show π/(2*π)=1/2 by field_simp] at h
  have b : e^2 ≤ 2^2 := by simpa using pow_le_pow_left₀ (abs_nonneg e) he 2
  linarith [mul_le_mul_of_nonneg_left b (mul_nonneg hp hk)]

theorem outer (x K B loss e : ℝ) (gap : B < 2*π) (close : |x-2*π| ≤ B)
    (hk : 0 ≤ K) (hl : loss ≤ 2)
    (geo : K*sin (x/2)^2 ≤ 1) (he : |e| ≤ |x-2*π|) :
    (1-B/(2*π))^2*(loss*K*e^2) ≤ 2*π^2 := by
  have g : K*sin ((x-2*π)/2)^2 ≤ 1 := by rwa [peak]
  have m : loss*e^2 ≤ 2^2*(x-2*π)^2/2 := by
    have h := pow_le_pow_left₀ (abs_nonneg e) he 2
    rw [sq_abs, sq_abs] at h
    nlinarith [mul_le_mul_of_nonneg_right hl (sq_nonneg e)]
  have t := ActionMark.point (x-2*π) B K 2 (loss*e^2) gap close hk m g
  linarith

theorem centered (w e : ℝ) (a b : ℝ) (hw : 0 ≤ w) :
    2*a*b*(w*e) ≤ a^2*w+b^2*(w*e^2) := by
  nlinarith [mul_nonneg hw (sq_nonneg (a-b*e))]

theorem weighted {ι : Type} [Fintype ι] (w e : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (pos : 0 < ∑ i, w i) :
    (∑ i, w i*e i)^2 ≤ (∑ i, w i)*(∑ i, w i*e i^2) := by
  let a := ∑ i, w i*e i
  let b := ∑ i, w i
  have h := sum_le_sum (s := univ) (fun i _ => centered (w i) (e i) a b (hw i))
  rw [← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum] at h
  apply le_of_mul_le_mul_left _ pos
  unfold a b at h
  linarith

theorem detected (D C c n T : ℝ) (hd : 0 < D) (hn : 0 < n)
    (gap : C < n*D*c^2) (bound : (T-c*D)^2 ≤ D*C/n) : T ≠ 0 := by
  intro hz
  rw [hz, zero_sub, neg_sq, le_div_iff₀ hn] at bound
  linarith [mul_lt_mul_of_pos_left gap hd]

theorem invisible (D C c : ℝ) (hd : 0 ≤ D) (hc : c ≠ 0)
    (b : ∀ n : ℕ, 0 < n → (0-c*D)^2 ≤ D*C/n) : D = 0 := by
  by_contra h
  have p := lt_of_le_of_ne hd (Ne.symm h)
  obtain ⟨n, hn⟩ := exists_nat_gt (max (C/(D*c^2)) 0)
  obtain ⟨v,k⟩ := max_lt_iff.mp hn
  rw [div_lt_iff₀ (by positivity)] at v
  exact detected D C c n 0 p k (by linarith) (b n (by exact_mod_cast k)) rfl

theorem half : cos (2*π*(1/2)) = -1 := by
  rw [show 2*π*(1/2)=π by ring, cos_pi]

theorem blind : cos (2*π*(1/4)) = 0 := by
  rw [show 2*π*(1/4)=π/2 by ring, cos_pi_div_two]

theorem cosineGap (x a : ℝ) (ha : |a| ≤ 1) :
    |cos (x*a)-cos (2*π*a)| ≤ |x-2*π| := by
  apply le_trans (Real.abs_cos_sub_cos_le _ _)
  rw [← sub_mul, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) ha

theorem finiteNoise (n C c ε b T : ℝ) (hn : 0 < n) (hb : 0 < b)
    (low : ε < |c| * b) (ht : |T| ≤ ε)
    (bound : (T-c*b)^2 ≤ b*C/n) :
    n*(|c| * b-ε)^2 ≤ b*C := by
  have h : |c| * b-ε ≤ |T-c*b| := by
    have x := abs_sub_abs_le_abs_sub (c*b) T
    rw [abs_mul, abs_of_pos hb, abs_sub_comm (c*b)] at x
    linarith
  have w := pow_le_pow_left₀ (sub_nonneg.mpr low.le) h 2
  rw [sq_abs] at w
  rw [le_div_iff₀ hn] at bound
  exact (mul_comm _ _).trans_le ((mul_le_mul_of_nonneg_right w hn.le).trans bound)

end ActionOffset
