import Mathlib

namespace RayTempo

noncomputable def hit (x d : ℝ) (j : Fin 9) : ℤ :=
  ⌊(((⌊x⌋ : ℝ) + 1 + (j.val : ℝ)) - x) / d + 1/2⌋

theorem crosses (x d : ℝ) (lo : 1/102 ≤ d) (hi : d ≤ 1/50) (j : Fin 9) :
    0 ≤ hit x d j ∧ hit x d j < 1000 ∧
    |x + (hit x d j : ℝ)*d - (⌊x⌋ + 1 + (j.val : ℝ))| ≤ 1/100 := by
  have hd : 0 < d := by linarith
  have hj : (j.val : ℝ) ≤ 8 := by exact_mod_cast (show j.val ≤ 8 by omega)
  have hj0 : 0 ≤ (j.val : ℝ) := by positivity
  have hx := Int.floor_le x
  have hy := Int.lt_floor_add_one x
  unfold hit
  generalize hz : ((⌊x⌋ + 1 + (j.val : ℝ)) - x) / d + 1/2 = z
  have eq : (z-1/2)*d = (⌊x⌋ + 1 + (j.val : ℝ)) - x :=
    (eq_div_iff hd.ne').mp (by linarith)
  have a := mul_le_mul_of_nonneg_right (Int.floor_le z) hd.le
  have b := mul_lt_mul_of_pos_right (Int.lt_floor_add_one z) hd
  refine ⟨?_, ?_, abs_le.mpr ⟨?_, ?_⟩⟩
  · apply Int.floor_nonneg.mpr
    nlinarith
  · apply Int.floor_lt.mpr
    push_cast
    nlinarith
  · linarith
  · linarith

theorem different (x d : ℝ) (lo : 1/102 ≤ d) (hi : d ≤ 1/50) :
    Function.Injective (hit x d) := by
  intro j k h
  have a := (crosses x d lo hi j).2.2
  rw [h] at a
  have b := (crosses x d lo hi k).2.2
  have ha := abs_le.mp a
  have hb := abs_le.mp b
  have l : (j.val : ℝ) < k.val + 1 := by linarith
  have r : (k.val : ℝ) < j.val + 1 := by linarith
  norm_cast at l r
  omega

theorem width (a b : ℝ) (ha : 100 ≤ a) (hb : a ≤ 102)
    (hl : 1 ≤ |b-a|) (hu : |b-a| ≤ 2) :
    1/102 ≤ |b-a|/a ∧ |b-a|/a ≤ 1/50 := by
  have h : 0 < a := by linarith
  rw [le_div_iff₀ h, div_le_iff₀ h]
  constructor <;> linarith

theorem odds {a b : ℝ} (ha : 0 < a) (h : b ≤ 11982) :
    a*b/(a*12000) ≤ 1997/2000 := by
  rw [div_le_iff₀ (by positivity)]
  nlinarith

end RayTempo
