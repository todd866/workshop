import Mathlib

namespace KitGame

-- Strict minus loose, conditional on zero, one or two strict partners.
noncomputable def gap (p a b c : ℝ) := (1-p)^2*a + 2*p*(1-p)*b + p^2*c
noncomputable def shared (p : ℝ) := gap p (-36/775) (-143/3075) (-4/99)
noncomputable def own (p : ℝ) := gap p (8/2325) (18/6355) (34/4059)
noncomputable def advantage (p r : ℝ) := r*(32/2475) + (1-r)*shared p

theorem lower (p a b c m : ℝ) (h : p ∈ Set.Icc (0 : ℝ) 1)
    (ha : m ≤ a) (hb : m ≤ b) (hc : m ≤ c) : m ≤ gap p a b c := by
  obtain ⟨h0,h1⟩ := h
  have hn : 0 ≤ 1-p := by linarith
  unfold gap
  calc
    m = (1-p)^2*m + 2*p*(1-p)*m + p^2*m := by ring
    _ ≤ _ := by gcongr

theorem own_wins (p : ℝ) (h : p ∈ Set.Icc (0 : ℝ) 1) :
    18/6355 ≤ own p := by
  apply lower _ _ _ _ _ h <;> norm_num

theorem shared_loses (p : ℝ) (h : p ∈ Set.Icc (0 : ℝ) 1) :
    shared p ≤ -4/99 := by
  have k := lower p (36/775) (143/3075) (4/99) (4/99) h
    (by norm_num) (by norm_num) le_rfl
  unfold shared gap
  unfold gap at k
  linarith

theorem founding (p : ℝ) (h : p ∈ Set.Icc (0 : ℝ) 1) :
    0 < advantage p (4/5) := by
  have k := lower p (-36/775) (-143/3075) (-4/99) (-143/3075) h
    (by norm_num) le_rfl (by norm_num)
  unfold advantage shared
  linarith

theorem invasion (r : ℝ) : 0 < advantage 0 r ↔ 891/1139 < r := by
  unfold advantage shared gap
  constructor <;> intro h <;> linarith

theorem protection (r : ℝ) : 0 < advantage 1 r ↔ 25/33 < r := by
  unfold advantage shared gap
  constructor <;> intro h <;> linarith

theorem copy_change (p s l : ℝ) (h : p*s + (1-p)*l ≠ 0) :
    p*s/(p*s+(1-p)*l) - p = p*(1-p)*(s-l)/(p*s+(1-p)*l) := by
  field_simp
  ring

end KitGame
