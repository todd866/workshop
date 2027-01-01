import Mathlib

namespace KitForecast

noncomputable def gain (p r : ℝ) :=
  (1-r)*((1-p)^2*(26/9075) + 2*p*(1-p)*(305962159/125448652725) +
    p^2*(3113829494/1543578282009)) - r*(2024/2791575) - 1/10000

theorem blind_bound {n d : ℝ} (hd : 0 < d) (h : 0 ≤ 7*d-225*n) :
    n/d ≤ 7/225 := by
  rw [div_le_iff₀ hd]
  linarith

theorem rare_profit : (37:ℝ)/1089 - 1/10000 > 7/225 := by norm_num

theorem declining (r : ℝ) (hr : r < 1) :
    StrictAntiOn (fun p => gain p r) (Set.Icc 0 1) := by
  intro p hp q hq hpq
  obtain ⟨hp0,_⟩ := hp
  obtain ⟨_,hq1⟩ := hq
  unfold gain
  apply sub_lt_sub_right
  apply sub_lt_sub_right
  apply mul_lt_mul_of_pos_left _ (by linarith)
  nlinarith [mul_pos (sub_pos.mpr hpq) (show 0 < p+q by linarith),
    mul_pos (sub_pos.mpr hpq) (show 0 < 2-p-q by linarith)]

theorem random_wins (p : ℝ) (hp : p ∈ Set.Icc (0:ℝ) 1) : 0 < gain p 0 := by
  exact lt_of_lt_of_le (show 0 < gain 1 0 by norm_num [gain])
    ((declining 0 (by norm_num)).antitoneOn hp (by simp) hp.2)

theorem clustered_loses (p : ℝ) (hp : p ∈ Set.Icc (0:ℝ) 1) :
    gain p (4/5) < 0 := by
  exact lt_of_le_of_lt ((declining (4/5) (by norm_num)).antitoneOn
    (by simp) hp hp.1) (show gain 0 (4/5) < 0 by norm_num [gain])

theorem coexistence :
    ∃! p : ℝ, p ∈ Set.Icc 0 1 ∧ gain p (3/4) = 0 := by
  obtain ⟨p,hp,he⟩ := intermediate_value_Icc' (show (0:ℝ) ≤ 1 by norm_num)
    (show ContinuousOn (fun q => gain q (3/4)) (Set.Icc 0 1) by
      unfold gain
      fun_prop) (show (0:ℝ) ∈ Set.Icc (gain 1 (3/4)) (gain 0 (3/4)) by
        norm_num [Set.mem_Icc,gain])
  exact ⟨p,⟨hp,he⟩,fun q hq =>
    (declining (3/4) (by norm_num)).injOn hq.1 hp (hq.2.trans he.symm)⟩

end KitForecast
