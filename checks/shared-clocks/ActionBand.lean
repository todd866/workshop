import ActionBudget

namespace ActionBand
open ActionBudget

theorem redshift (n : ℕ) (ω J L N : ℝ) (hn : 0 < N) :
    score n (2*(ω/N)*J) 1 (L/N) = score n (2*ω*J) 1 L := by
  convert rescale n (2*ω*J) 1 L N⁻¹ (by positivity) using 2 <;> ring

theorem affordable (n : ℕ) (E B N : ℝ) (hn : 0 < N) :
    (n:ℝ)*(E/N) ≤ B/N ↔ (n:ℝ)*E ≤ B := by
  rw [← mul_div_assoc, div_le_div_iff_of_pos_right hn]

-- A funded full-spend pair loses exactly the squared relative mismatch.
theorem loss (n : ℕ) (ω J L : ℝ) (hw : 0 < ω) (hj : 0 < J)
    (hf : L ≤ 2*ω*J) :
    4*L*score n (2*ω*J) 1 L =
      n*(2*ω*J)*(1-(1-L/ω/J)^2) := by
  have h : L/(2*ω*J) ≤ 1 := (div_le_one (by positivity)).mpr hf
  unfold score
  rw [max_eq_right (sub_nonneg.mpr h)]
  field_simp
  ring

theorem band (a b J : ℝ) (ha : 0 < a) (hab : a ≤ b) (hj : 0 < J) :
    max |1-a/J| |1-b/J| ≤ (b-a)/(b+a) ↔ J = (a+b)/2 := by
  have hb := ha.trans_le hab
  rw [max_le_iff, abs_le, abs_le, ← neg_div]
  simp only [show ∀ x : ℝ, 1-x/J = (J-x)/J from fun x => by field_simp]
  simp only [div_le_div_iff₀ hj (show 0 < b+a by positivity),
    div_le_div_iff₀ (show 0 < b+a by positivity) hj]
  constructor
  · rintro ⟨⟨_, h⟩, h', _⟩
    apply le_antisymm
    · apply le_of_mul_le_mul_left _ ha
      nlinarith
    · apply le_of_mul_le_mul_left _ hb
      nlinarith
  · rintro rfl
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith [mul_nonneg (sub_nonneg.mpr hab) (show 0 ≤ b+a by positivity)]

theorem inside (a b x J : ℝ) (hx : a ≤ x) (hy : x ≤ b) (hj : 0 < J) :
    |1-x/J| ≤ max |1-a/J| |1-b/J| := by
  apply abs_le.mpr
  constructor
  · have h := (abs_le.mp (le_max_right |1-a/J| |1-b/J|)).1
    linarith [div_le_div_of_nonneg_right hy hj.le]
  · have h := (abs_le.mp (le_max_left |1-a/J| |1-b/J|)).2
    linarith [div_le_div_of_nonneg_right hx hj.le]

theorem exampleHits :
    score 4 (2*1*(3/4)) 1 1 = 4/3 ∧ score 2 (2*2*(3/4)) 1 1 = 4/3 ∧
    score 3 2 1 1 = 3/2 := by norm_num [score]

theorem necessary (n : ℕ) (ω J L B d : ℝ) (hw : 0 < ω) (hj : 0 < J)
    (hb : 0 < B) (hd : 0 ≤ d) (hd' : d < 1)
    (cost : (n:ℝ)*(2*ω*J) ≤ B)
    (hit : B*(1-d^2) ≤ 4*L*score n (2*ω*J) 1 L) :
    |1-L/ω/J| ≤ d := by
  have hp : 0 < B*(1-d^2) := mul_pos hb (by nlinarith)
  have hf : L ≤ 2*ω*J := by
    by_contra! h
    have hh : 1 ≤ L/(2*ω*J) := (one_le_div (by positivity)).mpr h.le
    simp only [score, max_eq_left (sub_nonpos.mpr hh), mul_zero] at hit
    linarith
  rw [loss n ω J L hw hj hf] at hit
  have hn : 0 ≤ 1-(1-L/ω/J)^2 := by
    by_contra! h
    exact (not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos (by positivity) h.le)) (hp.trans_le hit)
  have hs := le_of_mul_le_mul_left (hit.trans (mul_le_mul_of_nonneg_right cost hn)) hb
  nlinarith [sq_abs (1-L/ω/J), abs_nonneg (1-L/ω/J)]

theorem common (n m : ℕ) (u v J L B : ℝ) (hu : 0 < u) (hv : 0 < v)
    (hj : 0 < J) (hl : 0 < L) (hb : 0 < B) (ord : L/u ≤ L/v)
    (c : (n:ℝ)*(2*u*J) ≤ B) (c' : (m:ℝ)*(2*v*J) ≤ B)
    (h : B*(1-((L/v-L/u)/(L/v+L/u))^2) ≤
      4*L*min (score n (2*u*J) 1 L) (score m (2*v*J) 1 L)) :
    J = (L/u+L/v)/2 := by
  have hd := div_nonneg (sub_nonneg.mpr ord) (show 0 ≤ L/v+L/u by positivity)
  have hd' : (L/v-L/u)/(L/v+L/u) < 1 := by
    rw [div_lt_one (by positivity)]
    linarith [show 0 < L/u by positivity]
  apply (band _ _ J (by positivity : 0 < L/u) ord hj).mp
  exact max_le (necessary n u J L B _ hu hj hb hd hd' c
    (h.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity))))
    (necessary m v J L B _ hv hj hb hd hd' c'
    (h.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity))))
end ActionBand
