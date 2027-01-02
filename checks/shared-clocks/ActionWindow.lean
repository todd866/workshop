import Mathlib
namespace ActionWindow
open Real Finset
noncomputable def angle (m : ℕ) := π / (m+1:ℝ)
noncomputable def v (m i : ℕ) := sin ((i+1:ℝ)*angle m)

theorem positive (m i : ℕ) (h : i < m) : 0 < v m i := by
  unfold v angle
  apply sin_pos_of_pos_of_lt_pi (by positivity)
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity : (0:ℝ) < m+1), mul_comm π]
  exact mul_lt_mul_of_pos_right (by simpa using (show (i:ℝ) < m by exact_mod_cast h)) pi_pos

theorem endpoint (m : ℕ) : v m m = 0 := by
  unfold v angle
  rw [mul_div_cancel₀ _ (by positivity : (m:ℝ)+1 ≠ 0), sin_pi]

theorem neighbor (m i : ℕ) :
    sin ((i:ℝ)*angle m) + v m (i+1) = 2*cos (angle m)*v m i := by
  let t := angle m
  change sin ((i:ℝ)*t) + sin (((↑(i+1:ℕ):ℝ)+1)*t) =
    2*cos t*sin ((i+1:ℝ)*t)
  rw [Nat.cast_succ, show ((i:ℝ)+1+1)*t = ((i:ℝ)+1)*t+t by ring,
    show (i:ℝ)*t = ((i:ℝ)+1)*t-t by ring, sin_sub, sin_add]
  ring

noncomputable def mass (m : ℕ) (x : ℕ → ℝ) := ∑ i ∈ range m, x i ^ 2
noncomputable def edges (m : ℕ) (x : ℕ → ℝ) := ∑ i ∈ range m, x i*x (i+1)

theorem identity (m : ℕ) (x : ℕ → ℝ) (endX : x m = 0) :
    2*cos (angle m)*mass m x - 2*edges m x =
      ∑ i ∈ range m, (v m (i+1)/v m i*x i^2 +
        sin (((i:ℝ)+1)*angle m)/v m (i+1)*x (i+1)^2 - 2*x i*x (i+1)) := by
  let L := fun i : ℕ => sin ((i:ℝ)*angle m)/v m i*x i^2
  have shift : (∑ i ∈ range m, L (i+1)) = ∑ i ∈ range m, L i := by
    have e := sum_range_sub L m
    rw [sum_sub_distrib, sub_eq_zero.mpr (by simp [L,endX] : L m = L 0)] at e
    exact sub_eq_zero.mp e
  have aux : (∑ i ∈ range m, sin (((i:ℝ)+1)*angle m)/v m (i+1)*x (i+1)^2) =
      ∑ i ∈ range m, L i := by simpa [L] using shift
  unfold mass edges
  rw [sum_sub_distrib, sum_add_distrib, aux, ← sum_add_distrib, mul_sum, mul_sum]
  congr 1
  · apply sum_congr rfl
    intro i hi
    have hp := positive m i (mem_range.mp hi)
    unfold L
    rw [← add_mul, ← add_div, add_comm (v m (i+1)), neighbor, mul_div_cancel_right₀ _ hp.ne']
  · simp [mul_assoc]

theorem optimal (m : ℕ) (x : ℕ → ℝ) (endX : x m = 0) :
    edges m x ≤ cos (angle m)*mass m x := by
  suffices h : 0 ≤ 2*cos (angle m)*mass m x - 2*edges m x by linarith
  rw [identity m x endX]
  apply sum_nonneg
  intro i hi
  have h := mem_range.mp hi
  by_cases last : i+1 = m
  · simp [last,endpoint,endX]
  have a := positive m i h
  have b := positive m (i+1) (by omega)
  change 0 ≤ v m (i+1)/v m i*x i^2 + v m i/v m (i+1)*x (i+1)^2 - _
  field_simp
  nlinarith [sq_nonneg (v m (i+1)*x i-v m i*x (i+1))]

theorem achieves (m : ℕ) : edges m (v m) = cos (angle m)*mass m (v m) := by
  have h := identity m (v m) (endpoint m)
  have e : 2*cos (angle m)*mass m (v m) - 2*edges m (v m) = 0 := by
    rw [h]
    apply sum_eq_zero
    intro i hi
    have t := mem_range.mp hi
    by_cases last : i+1 = m
    · simp [last,endpoint]
    have a := positive m i t
    have b := positive m (i+1) (by omega)
    change v m (i+1)/v m i*v m i^2 + v m i/v m (i+1)*v m (i+1)^2 - _ = 0
    field_simp
    ring
  linarith

theorem central (a : ℕ) : (2*a+1)*a.centralBinom^2 ≤ 16^a := by
  induction a with
  | zero => simp [Nat.centralBinom]
  | succ a ih =>
    apply Nat.le_of_mul_le_mul_left _ (show 0 < (a+1)^2 by positivity)
    rw [pow_succ 16]
    have h := Nat.succ_mul_centralBinom_succ a
    rw [← mul_assoc, mul_comm _ (2*(a+1)+1), mul_assoc (2*(a+1)+1),
      ← mul_pow, h]
    nlinarith [Nat.mul_le_mul_left (16*(a+1)^2) ih,
      show 0 ≤ (2*a+1)*a.centralBinom^2 by positivity]

-- Neighbouring layers k,k+1 of the g-bit cube.
noncomputable def weight (g k : ℕ) := √(((g:ℝ)-k)*(k+1:ℝ))
noncomputable def signal (g a m : ℕ) (x : ℕ → ℝ) :=
  2*∑ i ∈ range m, weight g (a+i)*x i*x (i+1)

theorem upper (g a m : ℕ) (x : ℕ → ℝ) (hx : ∀ i < m, 0 ≤ x i) (he : x m = 0) :
    signal g a m x ≤ ((g:ℝ)+1)*(cos (angle m)*mass m x) := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (optimal m x he) (by positivity))
  unfold signal edges
  rw [mul_sum, mul_sum]
  apply sum_le_sum
  intro i hi
  have h := mem_range.mp hi
  have hp : 0 ≤ x (i+1) := by
    rcases (show i+1 ≤ m by omega).eq_or_lt with e|e
    · rw [e,he]
    exact hx _ e
  have w : weight g (a+i) ≤ ((g:ℝ)+1)/2 := by
    unfold weight
    rw [sqrt_le_iff]
    exact ⟨by positivity,by nlinarith [sq_nonneg ((g:ℝ)-2*((a+i:ℕ):ℝ)-1)]⟩
  linarith [mul_le_mul_of_nonneg_right w (mul_nonneg (hx i h) hp)]

theorem attainable (g a m : ℕ) (center : 2*a+m = g+1) :
    (2*(a:ℝ))*(cos (angle m)*mass m (v m)) ≤ signal g a m (v m) := by
  rw [← achieves]
  unfold signal edges
  rw [mul_sum, mul_sum]
  apply sum_le_sum
  intro i hi
  have h := mem_range.mp hi
  by_cases e : i+1 = m
  · simp [e,endpoint]
  have b : (a:ℝ) ≤ (g:ℝ)-((a+i:ℕ):ℝ) := by
    rw [le_sub_iff_add_le]
    exact_mod_cast (show a+(a+i) ≤ g by omega)
  have c : (a:ℝ) ≤ ((a+i:ℕ):ℝ)+1 := by push_cast; linarith
  have w : (a:ℝ) ≤ weight g (a+i) :=
    Real.le_sqrt_of_sq_le (by rw [sq]; exact mul_le_mul b c (by positivity) (by linarith))
  linarith [mul_le_mul_of_nonneg_right w
    (mul_pos (positive m i h) (positive m (i+1) (by omega))).le]

theorem joint (a k m : ℕ) (x : ℕ → ℝ) (unit : mass m x = 1) :
    (∑ i ∈ range m, x i * √((Nat.choose (2*a) (k+i):ℕ):ℝ))^2 ≤ m*(a.centralBinom:ℝ) := by
  apply (sum_mul_sq_le_sq_mul_sq _ _ _).trans
  unfold mass at unit
  rw [unit, one_mul]
  calc
    _ ≤ ∑ _i ∈ range m, (a.centralBinom:ℝ) := by
      apply sum_le_sum
      intro i _
      rw [Real.sq_sqrt (by positivity)]
      have h := Nat.choose_le_middle (k+i) (2*a)
      rw [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] at h
      exact_mod_cast h
    _ = _ := by simp

theorem decay (a m : ℕ) (p : ℝ) (hp : 0 ≤ p)
    (bound : p*4^a ≤ m*(a.centralBinom:ℝ)) :
    (2*(a:ℝ)+1)*p^2 ≤ (m:ℝ)^2 := by
  have h : (2*(a:ℝ)+1)*(a.centralBinom:ℝ)^2 ≤ (16:ℝ)^a := by exact_mod_cast central a
  have q := pow_le_pow_left₀ (by positivity) bound 2
  rw [mul_pow, mul_pow, ← pow_mul, mul_comm a 2, pow_mul, show (4:ℝ)^2 = 16 by norm_num] at q
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < 16^a by positivity)
  linarith only [mul_le_mul_of_nonneg_left q (by positivity : 0 ≤ 2*(a:ℝ)+1),
    mul_le_mul_of_nonneg_left h (sq_nonneg (m:ℝ))]

theorem millionLocal :
    0.99 < (1 + signal 1000000 499993 15 (v 15) /
      (1000000 * mass 15 (v 15))) / 2 := by
  have hm : 0 < mass 15 (v 15) := by
    exact sum_pos (fun i hi => pow_pos (positive 15 i (mem_range.mp hi)) 2)
      (nonempty_range_iff.mpr (by decide))
  have h := attainable 1000000 499993 15 (by decide)
  have e : angle 15 = π/16 := by unfold angle; norm_num
  have cp : 0 < cos (π/16) :=
    cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  have cq : 0 < cos (π/8) :=
    cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  have q := cos_two_mul (π/8)
  rw [show 2*(π/8) = π/4 by ring, cos_pi_div_four] at q
  have r : (1.414:ℝ) < √2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_nonneg 2]
  have lower : 0.9238 < cos (π/8) := by nlinarith
  have t := cos_two_mul (π/16)
  rw [show 2*(π/16) = π/8 by ring] at t
  have c : 0.9807 < cos (angle 15) := by rw [e]; nlinarith
  push_cast at h
  have b : (0.98:ℝ) < signal 1000000 499993 15 (v 15) /
      (1000000 * mass 15 (v 15)) := by
    rw [lt_div_iff₀ (by positivity)]
    linarith [mul_lt_mul_of_pos_right c hm]
  linarith

theorem millionJoint (p : ℝ) (hp : 0 ≤ p)
    (bound : (1000000+1)*p^2 ≤ 15^2) :
    p < 0.015 := by
  nlinarith
end ActionWindow
