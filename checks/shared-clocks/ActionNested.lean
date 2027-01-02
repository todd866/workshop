import Mathlib
namespace ActionNested
noncomputable section
def n (k s : ℝ) := Real.sqrt ((21/20+k*s)^2-1)
def gap (s : ℝ) := n 22 s + n 0 s - n 11 s - n 9 s
theorem root : ∃ s ∈ Set.Icc (1/1000 : ℝ) (1/250), gap s = 0 := by
  have hc : Continuous gap := by unfold gap n; fun_prop
  apply intermediate_value_Icc' (by norm_num : (1/1000 : ℝ) ≤ 1/250) hc.continuousOn
  constructor
  · have h22 : n 22 (1/250) ≤ 543180/1000000 := by
      unfold n
      rw [Real.sqrt_le_iff]
      norm_num
    have h0 : n 0 (1/250) ≤ 320157/1000000 := by
      unfold n
      rw [Real.sqrt_le_iff]
      norm_num
    have h11 : 443662/1000000 ≤ n 11 (1/250) := by
      unfold n
      rw [Real.le_sqrt (by norm_num) (by norm_num)]
      norm_num
    have h9 : 423551/1000000 ≤ n 9 (1/250) := by
      unfold n
      rw [Real.le_sqrt (by norm_num) (by norm_num)]
      norm_num
    unfold gap
    linarith
  · have h22 : 386243/1000000 ≤ n 22 (1/1000) := by
      unfold n
      rw [Real.le_sqrt (by norm_num) (by norm_num)]
      norm_num
    have h0 : 320156/1000000 ≤ n 0 (1/1000) := by
      unfold n
      rw [Real.le_sqrt (by norm_num) (by norm_num)]
      norm_num
    have h11 : n 11 (1/1000) ≤ 354572/1000000 := by
      unfold n
      rw [Real.sqrt_le_iff]
      norm_num
    have h9 : n 9 (1/1000) ≤ 348542/1000000 := by
      unfold n
      rw [Real.sqrt_le_iff]
      norm_num
    unfold gap
    linarith
theorem level (k s : ℝ) (hk : k ∈ Set.Icc (0 : ℝ) 22)
    (hs : s ∈ Set.Icc (1/1000 : ℝ) (1/250)) :
    0 < n k s ∧ n k s < 1 := by
  obtain ⟨a,b⟩ := hk
  obtain ⟨c,d⟩ := hs
  have lo : 1 < 21/20+k*s := by nlinarith
  have hi : 21/20+k*s ≤ 569/500 := by nlinarith
  unfold n
  exact ⟨Real.sqrt_pos.2 (by nlinarith), (Real.sqrt_lt (by nlinarith) (by norm_num)).2 (by nlinarith)⟩
theorem additive (s : ℝ) (h : gap s = 0) :
    (1-n 22 s)+(1-n 0 s) = (1-n 11 s)+(1-n 9 s) := by
  unfold gap at h
  linarith
theorem fixedMass (y f : ℝ) (hy : y^2 = f^2-1) :
    (1-y)-(1-y)^2/2 + (f-1)*f - (f-1)^2/2 = 1/2 := by linarith
def row : Fin 4 → Fin 4 → ℂ :=
  ![![1,1,1,1], ![1,Complex.I,-Complex.I,-1], ![1,-1,-1,1], ![1,-Complex.I,Complex.I,-1]]
theorem basis (i j : Fin 4) :
    (∑ k : Fin 4, star (row i k) * row j k) = if i=j then 4 else 0 := by
  fin_cases i <;> fin_cases j <;> norm_num [Fin.sum_univ_succ, row, Complex.I_mul_I]
theorem determinant (i : Fin 4) :
    row i 0 * row i 3 - row i 1 * row i 2 = if i.val % 2 = 0 then 0 else -2 := by
  fin_cases i <;> norm_num [row, Complex.I_mul_I]
def weights (B L E : ℝ) (gain : ℝ → ℝ) (t h : ℝ) :=
  ⌊B/E⌋₊ * max 0 (gain (E*t/h) - L/E)
theorem rescale (B L E t h c : ℝ) (hc : 0 < c) (gain : ℝ → ℝ) :
    weights B L E gain (c*t) (c*h) = weights B L E gain t h := by
  have eq : E*(c*t)/(c*h) = E*t/h := by
    rw [← mul_assoc, mul_comm E c, mul_assoc, mul_div_mul_left _ _ hc.ne']
  simp only [weights, eq]

variable {G I : Type} [Fintype G] [Fintype I]
def select (w : G → I → ℝ) (p : G → I → ℝ) (g : G) (i : I) :=
  let out := fun a => ∑ j, p a j * w a j
  let share := out g / ∑ a, out a
  share * ((p g i * w g i / out g + p g i / (∑ j, p g j)) / 2)
theorem reversible (E t h φ : ℝ) : (φ + E*t/h) + E*(-t)/h = φ := by ring
theorem allRounds (B L t h c : ℝ) (hc : 0 < c)
    (E : G → I → ℝ) (gain : G → I → ℝ → ℝ) (p : G → I → ℝ) (m : ℕ) :
    (select (fun g i => weights B L (E g i) (gain g i) (c*t) (c*h)))^[m] p =
    (select (fun g i => weights B L (E g i) (gain g i) t h))^[m] p := by
  simp only [rescale B L _ t h c hc]
end
end ActionNested
