import ActionWindow
namespace ActionBinary
open Real Finset

noncomputable def grid (L j : ℕ) := 2*j*(π/L)-π/2
noncomputable def wave (L k j : ℕ) := cos (k*grid L j)

theorem cancel (L k : ℕ) (hk : 0 < k) (hl : k < L) :
    ∑ j ∈ range L, wave L k j = 0 := by
  have hL : 0 < L := by omega
  have hp : (0:ℝ) < L := by positivity
  let a := k*(π/L)
  have ha : 0 < sin a := by
    apply sin_pos_of_pos_of_lt_pi (by unfold a; positivity)
    unfold a
    rw [← mul_div_assoc, div_lt_iff₀ hp, mul_comm π]
    exact mul_lt_mul_of_pos_right (by exact_mod_cast hl) pi_pos
  let F (j : ℕ) := sin (k*grid L j - a)
  have step (j : ℕ) : 2*sin a*wave L k j = F (j+1)-F j := by
    unfold F wave
    rw [show k*grid L (j+1)-a = k*grid L j+a by
      unfold grid a; push_cast; ring, sin_add, sin_sub]
    ring
  have endF : F L = F 0 := by
    unfold F
    rw [show k*grid L L-a = (k*grid L 0-a)+k*(2*π) by
      unfold grid; push_cast; field_simp; ring, sin_add_nat_mul_two_pi]
  apply mul_left_cancel₀ (show 2*sin a ≠ 0 by positivity)
  rw [mul_zero, mul_sum]
  simp_rw [step, sum_range_sub, endF, sub_self]

theorem extract (L k : ℕ) (_hL : 2 < L) (hk : k+1 < L) :
    ∑ j ∈ range L, cos (grid L j)*wave L k j = if k = 1 then (L:ℝ)/2 else 0 := by
  cases k with
  | zero => simpa [wave] using cancel L 1 (by decide) (by omega)
  | succ k =>
    have h (j : ℕ) : 2*(cos (grid L j)*wave L (k+1) j) =
        wave L (k+2) j + wave L k j := by
      unfold wave
      rw [show ((↑(k+2:ℕ)):ℝ)*grid L j = (↑(k+1:ℕ):ℝ)*grid L j+grid L j by
        push_cast; ring, show (k:ℝ)*grid L j = (↑(k+1:ℕ):ℝ)*grid L j-grid L j by
        push_cast; ring, cos_add, cos_sub]
      ring
    apply mul_left_cancel₀ (show (2:ℝ) ≠ 0 by norm_num)
    rw [mul_sum]
    simp_rw [h, sum_add_distrib, cancel L (k+2) (by omega) hk, zero_add]
    by_cases he : k = 0
    · subst k; simp [wave]; ring
    · rw [cancel L k (by omega) (by omega)]
      simp [he]

noncomputable def profile (L : ℕ) (b : ℕ → ℝ) (j : ℕ) :=
  ∑ k ∈ range (L-1), b k * wave L k j

theorem ceiling (L : ℕ) (hl : 2 < L) (b : ℕ → ℝ)
    (bounded : ∀ j < L, |profile L b j| ≤ 1) :
    b 1 * (L/2:ℝ) ≤ ∑ j ∈ range L, |cos (grid L j)| := by
  have e : (∑ j ∈ range L, cos (grid L j)*profile L b j) = b 1*(L/2:ℝ) := by
    unfold profile
    simp_rw [mul_sum]
    rw [sum_comm, sum_eq_single_of_mem 1 (mem_range.mpr (by omega))]
    · simp_rw [mul_left_comm (cos _) (b 1), ← mul_sum, extract L 1 hl (by omega)]
      simp
    · intro k hk hn
      have t := mem_range.mp hk
      simp_rw [mul_left_comm (cos _) (b k), ← mul_sum, extract L k hl (by omega)]
      simp [hn]
  rw [← e]
  apply sum_le_sum
  intro j hj
  apply (le_abs_self _).trans
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (bounded j (mem_range.mp hj))

noncomputable def total (L : ℕ) (b : ℝ) :=
  ∑ j ∈ range L, |cos (grid L j+b)|

theorem sumGrid (r : ℕ) (hr : 0 < r) (b : ℝ)
    (hb : 0 ≤ b) (hend : b ≤ π/((r+r:ℕ):ℝ)) :
    total (r+r) b * sin (π/((r+r:ℕ):ℝ)) = 2*cos (b-π/((r+r:ℕ):ℝ)) := by
  let a := π/((r+r:ℕ):ℝ)
  have ha : 0 < a := by unfold a; positivity
  have period : 2*(r:ℝ)*a = π := by unfold a; push_cast; field_simp; ring
  let u := fun j : ℕ => 2*(j:ℝ)*a+b
  let f := fun j => cos (u j-a)
  have e (j : ℕ) : cos (grid (r+r) j+b) = sin (u j) := by
    rw [show grid (r+r) j+b = u j-π/2 by unfold grid u a; ring, cos_sub_pi_div_two]
  have t (j : ℕ) (hj : j < r) :
      (|cos (grid (r+r) j+b)|+|cos (grid (r+r) (r+j)+b)|)*sin a = f j-f (j+1) := by
    have h : (j:ℝ)+1 ≤ r := by exact_mod_cast hj
    have pos : 0 ≤ sin (u j) := by
      apply sin_nonneg_of_nonneg_of_le_pi (by unfold u; positivity)
      unfold u
      change b ≤ a at hend
      nlinarith [mul_le_mul_of_nonneg_right h ha.le]
    rw [e, e, show u (r+j) = u j + π by unfold u; push_cast; linarith,
      sin_add_pi, abs_neg, abs_of_nonneg pos]
    unfold f
    rw [show u (j+1)-a = u j+a by unfold u; push_cast; ring, cos_sub (u j) a, cos_add (u j) a]
    ring
  unfold total
  rw [sum_range_add, ← sum_add_distrib, sum_mul]
  rw [sum_congr rfl (fun j hj => t j (mem_range.mp hj)), sum_range_sub']
  change f 0 - f r = 2*cos (b-a)
  unfold f u
  rw [period, show π+b-a = b-a+π by ring, cos_add_pi]
  push_cast
  ring

theorem matchGrid (r : ℕ) (hr : 0 < r) :
    total (r+r) 0 = cos (π/((r+r:ℕ):ℝ))*total (r+r) (π/((r+r:ℕ):ℝ)) := by
  let a := π/((r+r:ℕ):ℝ)
  have ha : 0 < a := by unfold a; positivity
  have h : 0 < sin a := by
    apply sin_pos_of_pos_of_lt_pi ha
    have ht : (1:ℝ) < ((r+r:ℕ):ℝ) := by exact_mod_cast (show 1 < r+r by omega)
    unfold a
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [pi_pos]
  have e := sumGrid r hr 0 le_rfl ha.le
  have k := sumGrid r hr a ha.le le_rfl
  simp only [zero_sub, cos_neg] at e
  change total (r+r) a * sin a = 2*cos (a-a) at k
  rw [sub_self, cos_zero, mul_one] at k
  apply mul_right_cancel₀ h.ne'
  rw [mul_assoc, e, k, mul_comm]

-- Two distinct unoriented axes assigned the same decoder.
theorem merged (a b : ℝ) (h : |cos (a-b)| ≤ 0.924) :
    |cos a|+|cos b| ≤ 1.97 := by
  have id : cos a^2 + cos b^2 = 1 + cos (a+b)*cos (a-b) := by
    rw [cos_add, cos_sub]
    linear_combination sin b^2 * sin_sq_add_cos_sq a +
      (1-cos a^2) * sin_sq_add_cos_sq b
  have ha := abs_cos_le_one (a+b)
  have he : cos (a+b)*cos (a-b) ≤ 0.924 := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) ha).trans h
  nlinarith [sq_abs (cos a), sq_abs (cos b), sq_nonneg (|cos a|-|cos b|)]

theorem loss (f : Fin 8 → ℝ) (bounded : ∀ i, f i ≤ 1)
    (a b : Fin 8) (ne : a ≠ b) (bad : f a+f b ≤ 1.97) :
    (∑ i, f i) ≤ 7.97 := by
  let s := (univ : Finset (Fin 8)).erase a
  have hb : b ∈ s := mem_erase.mpr ⟨ne.symm, mem_univ _⟩
  have e := sum_le_sum (s := s.erase b) (fun i _ => bounded i)
  have hcard : (s.erase b).card = 6 := by
    rw [card_erase_of_mem hb, show s.card = 7 by simp [s]]
  rw [sum_const, hcard, nsmul_eq_mul] at e
  have h1 := add_sum_erase univ f (mem_univ a)
  have h2 := add_sum_erase s f hb
  change f a + ∑ i ∈ s, f i = ∑ i, f i at h1
  norm_num at e
  linarith

theorem threeBits {α : Type} [Fintype α] (msg : Fin 8 → α)
    (err : Fin 8 → ℝ) (bias : ℝ) (hb : 0 ≤ bias) (top : bias ≤ 0.981)
    (apart : ∀ a b, a ≠ b → msg a = msg b → |cos (err a - err b)| ≤ 0.924)
    (good : 0.99 < (1+bias*(∑ i, |cos (err i)|)/8)/2) :
    8 ≤ Fintype.card α := by
  have inj : Function.Injective msg := by
    intro a b eq
    by_contra ne
    have v := loss (fun i => |cos (err i)|) (fun i => abs_cos_le_one _) a b ne
      (merged _ _ (apart a b ne eq))
    linarith [mul_le_mul_of_nonneg_left v hb]
  simpa using Fintype.card_le_of_injective msg inj

theorem axis (t : ℝ) (j : ℕ) (_h : j < 8) :
    cos ((t + (j+8:ℝ)*π/8) - (t+j*π/8)) = -1 := by
  rw [show t + (j+8:ℝ)*π/8 - (t+j*π/8) = π by ring, cos_pi]
end ActionBinary
