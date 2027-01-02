import ActionBudget

namespace ActionResponse

noncomputable def gain (x : ℝ) := 1/(1+x^2)
noncomputable def value (r x : ℝ) := x/(1+x^2) - r*x^2
noncomputable def balance (r x : ℝ) := 1-x^2-2*r*x*(1+x^2)^2
noncomputable def action (B T n : ℝ) := B*T/(2*n^2)

-- Real and imaginary components of (1 + i x) H = 1.
theorem filterGain (a b x : ℝ) (h : a-x*b = 1) (k : b+x*a = 0) :
    a^2+b^2 = gain x := by
  unfold gain
  rw [eq_div_iff (by positivity : (1:ℝ)+x^2 ≠ 0)]
  linear_combination (a-x*b+1)*h + (b+x*a)*k

theorem falls (x y : ℝ) (hx : 0 ≤ x) (h : x < y) : gain y < gain x := by
  unfold gain
  exact one_div_lt_one_div_of_lt (by positivity) (by nlinarith)

-- Feasible n trials require n units of phase and n draws of E.
theorem bound (B T t L w E n : ℝ) (_hb : 0 < B) (ht : 0 < T) (hd : 0 < t)
    (hl : 0 < L) (he : 0 < E) (hn : 0 < n) (time : n ≤ w*T) (cost : n*E ≤ B) :
    n*(gain (w*t)-L/E) ≤ n*(gain (n/T*t)-L/(B/n)) := by
  apply mul_le_mul_of_nonneg_left _ hn.le
  apply sub_le_sub
  · have h := (div_le_iff₀ ht).mpr time
    rcases h.eq_or_lt with h|h
    · rw [h]
    exact (falls _ _ (by positivity) (mul_lt_mul_of_pos_right h hd)).le
  · exact div_le_div_of_nonneg_left hl.le he ((le_div_iff₀ hn).mpr (by linarith))

theorem normalize (B T t L : ℝ) (n : ℕ) (hb : 0 < B) (ht : 0 < T) (hd : 0 < t)
    (hn : 0 < (n:ℝ)) :
    ActionBudget.score n (B/n) (gain (n/T*t)) L =
      T/t * max 0 (value (L*T/(B*t)) (n/T*t)) := by
  unfold ActionBudget.score value gain
  rw [mul_max_of_nonneg _ _ hn.le, mul_max_of_nonneg _ _ (by positivity : 0 ≤ T/t)]
  simp only [mul_zero]
  congr 1
  field_simp

theorem root (r : ℝ) (hr : 0 < r) :
    ∃ x ∈ Set.Ioo (0:ℝ) 1, balance r x = 0 := by
  have c : Continuous (balance r) := by unfold balance; fun_prop
  obtain ⟨x,hx,e⟩ := intermediate_value_Icc' (show (0:ℝ) ≤ 1 by norm_num)
    c.continuousOn (show (0:ℝ) ∈ Set.Icc (balance r 1) (balance r 0) by
      unfold balance; constructor <;> nlinarith)
  refine ⟨x, ⟨hx.1.lt_of_ne ?_, hx.2.lt_of_ne ?_⟩, e⟩ <;>
    intro he <;> subst x <;> unfold balance at e <;> nlinarith

theorem gap (r x y : ℝ) (h : balance r x = 0) :
    value r x - value r y =
    (y-x)^2*(r+(2*x+y*(1-x^2))/((1+x^2)^2*(1+y^2))) := by
  unfold value
  unfold balance at h
  field_simp
  linear_combination (x-y)*(1+y^2)*h

theorem wins (r x y : ℝ) (hr : 0 < r) (hx : x ∈ Set.Ioo (0:ℝ) 1)
    (hy : 0 ≤ y) (hne : y ≠ x) (h : balance r x = 0) :
    value r y < value r x := by
  rw [← sub_pos, gap _ _ _ h]
  have hp := hx.1
  have hs : 0 < 1-x^2 := by nlinarith [hx.2]
  have hd := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
  positivity

theorem commonRescale (B T t L c n : ℝ) (hc : 0 < c) :
    L*(T/c)/(B*(t/c)) = L*T/(B*t) ∧ n/(T/c)*(t/c) = n/T*t ∧
    action B (T/c) n = action B T n / c := by
  unfold action
  refine ⟨?_, ?_, ?_⟩ <;> simp only [div_eq_mul_inv, mul_inv_rev, inv_inv] <;>
    field_simp

theorem static (B T t L N n : ℝ) (hn : 0 < N) :
    (L/N)*(N*T)/((B/N)*(N*t)) = L*T/(B*t) ∧ n/(N*T)*(N*t) = n/T*t ∧
    action (B/N) (N*T) n = action B T n := by
  unfold action
  refine ⟨?_, ?_, ?_⟩ <;> field_simp

theorem localAction (B T n : ℝ) (ht : 0 < T) (hn : 0 < n) :
    (B/n)/(2*(n/T)) = action B T n := by
  unfold action
  field_simp

theorem fasterLoses (T t L E n w : ℝ) (ht : 0 < T) (hd : 0 < t)
    (hn : 0 < n) (hw : n/T < w) :
    n*(gain (w*t)-L/E) < n*(gain (n/T*t)-L/E) := by
  exact mul_lt_mul_of_pos_left (sub_lt_sub_right
    (falls _ _ (by positivity) (mul_lt_mul_of_pos_right hw hd)) _) hn

theorem integerWinner (n : ℕ) (hne : n ≠ 5) :
    ActionBudget.score n (125/n) (gain (n/10*1)) 6 <
    ActionBudget.score 5 (125/5) (gain (5/10*1)) 6 := by
  by_cases h0 : n = 0
  · subst n
    norm_num [ActionBudget.score, gain]
  rw [normalize 125 10 1 6 n (by norm_num) (by norm_num) (by norm_num)
    (by exact_mod_cast Nat.pos_of_ne_zero h0)]
  have hw := wins (6*10/(125*1)) (1/2) (n/10*1) (by norm_num)
    (by norm_num [Set.mem_Ioo]) (by positivity)
    (by intro e; apply hne; exact_mod_cast (show (n:ℝ) = 5 by linarith)) (by norm_num [balance])
  have hu : value (6*10/(125*1)) (1/2) = 7/25 := by norm_num [value]
  rw [hu] at hw
  have hl := max_lt (by norm_num : (0:ℝ) < 7/25) hw
  have eq : ActionBudget.score 5 (125/5) (gain (5/10*1)) 6 = 14/5 := by
    norm_num [ActionBudget.score, gain]
  rw [eq]
  linarith

noncomputable def member (n : ℕ) (s u : ℝ) :=
  ActionBudget.score n (u*125/n) (gain (s*n/10)) 6

noncomputable def group (n : ℕ) :=
  member n 1 1 + member n 1 (3/4) +
  member n (5/4) 1 + member n (5/4) (3/4) +
  member n 2 1 + member n 2 (3/4)

theorem reversal : member 4 1 1 < member 5 1 1 ∧ group 5 < group 4 := by
  norm_num [group, member, ActionBudget.score, gain]
end ActionResponse
