import DimensionalUnification.Gravity

/-!
# Two universes that meet the conditions of `Horizons.einstein_iff_nothing_wasted`

The theorem is about anything that satisfies `Horizons`. This file builds two such things, so the theorem is not empty, and it can come out
either way.

* `expanding`: a universe with matter at every point, in every dimension `d ≥ 3`. Every crossing records something, none wastes heat, and
  Einstein's equation holds with `Λ = 0`.
* `dust`: matter at rest in flat space. Its energy is conserved and it obeys the second law, but space does not curve. So every crossing
  records nothing and wastes everything that crosses, and Einstein's equation fails for every `Λ`.

In both, every crossing is a record in **one state of the whole** (`Crossing.every_amount`).

`Horizons` takes energy and Ricci's curvature as matrices in an orthonormal frame, so the matrices are written out here. That those of
`expanding` belong to a metric is proved in `Hangs/Expanding.lean` (`ricci_eq`, `stress_eq`, `frame`): the metric is `e^{2t} η`, the frame is the
coordinate axes times `e^{-t}`, and the matter is a scalar field that obeys its wave equation. The two files cannot be imported together,
because the workshop's package and the core's have the same module names.

To check it, from a built copy of `todd866/dimensional-unification` (checked against `6c9dffd`): `lake env lean PATH/TO/CoreExample.lean`.
-/

namespace DimensionalUnification.CoreExample

open Matrix

noncomputable section

variable {d : ℕ}

/-- The matrix with a one for time and zeros elsewhere. -/
def time (d : ℕ) : Matrix (Fin d) (Fin d) ℝ := diagonal fun i => if i.val = 0 then 1 else 0

theorem on_add (A B : Matrix (Fin d) (Fin d) ℝ) (k : Fin d → ℝ) : on (A + B) k = on A k + on B k := by
  simp [on, add_mulVec, dotProduct_add]

theorem on_smul (c : ℝ) (A : Matrix (Fin d) (Fin d) ℝ) (k : Fin d → ℝ) : on (c • A) k = c * on A k := by
  simp [on, smul_mulVec]

theorem on_time (hd : 0 < d) (k : Fin d → ℝ) : on (time d) k = k ⟨0, hd⟩ ^ 2 := by
  rw [on, time, dotProduct, Finset.sum_eq_single ⟨0, hd⟩]
  · simp [mulVec_diagonal]; ring
  · intro i _ hi
    have : i.val ≠ 0 := fun h => hi (Fin.ext h)
    simp [mulVec_diagonal, this]
  · simp

/-- A ray of light moves in time. -/
theorem time_pos (hd : 0 < d) {k : Fin d → ℝ} (hk : IsNull k) : 0 < k ⟨0, hd⟩ ^ 2 := by
  refine sq_pos_of_ne_zero fun h0 => hk.2 (funext fun i => ?_)
  have h : ∑ i : Fin d, k i ^ 2 = 0 := by
    rw [← hk.1, on, dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i.val = 0
    · have : i = ⟨0, hd⟩ := Fin.ext hi
      subst this; simp [h0]
    · simp [η, mulVec_diagonal, hi]; ring
  exact pow_eq_zero_iff two_ne_zero |>.1 ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _).1 h i (Finset.mem_univ i))

/-- One state of the whole with a crossing for every amount of entropy. -/
def whole : State → ℂ := Crossing.every_amount.choose

/-- The crossing that records `S`. -/
def crossing (S : ℝ) (hS : 0 ≤ S) : Crossing whole := (Crossing.every_amount.choose_spec.2.2 S hS).choose

theorem recorded_crossing (S : ℝ) (hS : 0 ≤ S) : (crossing S hS).recorded = S := (Crossing.every_amount.choose_spec.2.2 S hS).choose_spec

theorem diagonal_entries {a b c e : ℝ} (hd : 2 ≤ d) (h : a • time d + b • η d = c • time d + e • η d) : a - b = c - e ∧ b = e := by
  have h0 := congrFun (congrFun h ⟨0, by omega⟩) ⟨0, by omega⟩
  have h1 := congrFun (congrFun h ⟨1, by omega⟩) ⟨1, by omega⟩
  simp [time, η] at h0 h1
  exact ⟨by linarith, h1⟩

theorem trace_η_time (hd : 0 < d) : (η d * time d).trace = -1 := by
  rw [η, time, diagonal_mul_diagonal, trace_diagonal, Finset.sum_eq_single ⟨0, hd⟩]
  · simp
  · intro i _ hi
    have : i.val ≠ 0 := fun h => hi (Fin.ext h)
    simp [this]
  · simp

theorem trace_η_η : (η d * η d).trace = d := by
  have : (fun i : Fin d => (if i.val = 0 then (-1 : ℝ) else 1) * if i.val = 0 then -1 else 1) = fun _ => 1 := by
    funext i; split_ifs <;> norm_num
  rw [η, diagonal_mul_diagonal, trace_diagonal, this]; simp

theorem trace_comb (hd : 0 < d) (a b : ℝ) : (η d * (a • time d + b • η d)).trace = b * d - a := by
  rw [Matrix.mul_add, trace_add, Matrix.mul_smul, Matrix.mul_smul, trace_smul, trace_smul, trace_η_time hd, trace_η_η, smul_eq_mul, smul_eq_mul]
  ring

theorem isSymm_comb (a b : ℝ) : (a • time d + b • η d).IsSymm := ((isSymm_diagonal _).smul a).add ((isSymm_diagonal _).smul b)

variable (hd : 3 ≤ d) {ħ s : ℝ} (ħ_pos : 0 < ħ) (s_pos : 0 < s)

/-- `e^{-2t}`, at the coordinate time `t` of the event `x`. -/
def shrink (x : Fin d → ℝ) : ℝ := Real.exp (-2 * x ⟨0, by omega⟩)

/-- **The expanding universe.** The field's strength is `a² = (d - 2) ħ s / 2π`. -/
def expanding : Horizons (Fin d → ℝ) d where
  T x := ((d - 2) * (ħ * s / (2 * Real.pi)) * shrink hd x) • time d +
    (-((d - 2) * (ħ * s / (2 * Real.pi)) * shrink hd x * ((d - 3) / 2))) • η d
  R x := ((d - 2) * shrink hd x) • time d + ((d - 2) * shrink hd x) • η d
  T_symm _ := isSymm_comb _ _
  R_symm _ := isSymm_comb _ _
  bianchi α f h := by
    refine ⟨0, fun x => ?_⟩
    have e := h x
    rw [smul_add, smul_smul, smul_smul, add_assoc, ← add_smul] at e
    obtain ⟨e0, e1⟩ := diagonal_entries (by omega) e
    rw [trace_comb (by omega)]
    linear_combination (-(d - 3) / 2 : ℝ) * e0 - ((d : ℝ) - 1) / 2 * e1
  ħ := ħ
  s := s
  ħ_pos := ħ_pos
  s_pos := s_pos
  ψ := whole
  crossing x k hk := crossing (s * on (((d - 2) * shrink hd x) • time d + ((d - 2) * shrink hd x) • η d) k) <| by
    have : (3 : ℝ) ≤ d := by exact_mod_cast hd
    have : 0 ≤ (d : ℝ) - 2 := by linarith
    have := (Real.exp_pos (-2 * x ⟨0, by omega⟩)).le
    rw [on_add, on_smul, on_smul, hk.1, on_time (by omega), shrink]
    positivity
  second_law x k hk := by
    rw [recorded_crossing]
    simp only [on_add, on_smul, hk.1]
    exact le_of_eq (by ring)
  area_counts x k hk := (recorded_crossing _ _).symm

/-- **Nothing is wasted in it**, and every crossing records something. -/
theorem expanding_wastes_nothing (x k : Fin d → ℝ) (hk : IsNull k) :
    (expanding hd ħ_pos s_pos).waste x k hk = 0 ∧ 0 < ((expanding hd ħ_pos s_pos).crossing x k hk).recorded := by
  have h3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have h2 : 0 < (d : ℝ) - 2 := by linarith
  have hx : 0 < shrink hd x := Real.exp_pos _
  have hk0 := time_pos (by omega) hk
  constructor
  · rw [Horizons.waste, ← Horizons.area_counts]
    simp only [expanding, on_add, on_smul, hk.1]
    ring
  · rw [← Horizons.area_counts]
    simp only [expanding, on_add, on_smul, hk.1, on_time (show 0 < d by omega)]
    positivity

/-- **THEOREM.** Einstein's equation holds in it, with `Λ = 0` and matter at every point. -/
theorem expanding_einstein (x : Fin d → ℝ) : (expanding hd ħ_pos s_pos).R x - (1 / 2 * (η d * (expanding hd ħ_pos s_pos).R x).trace) • η d =
    (8 * Real.pi * (expanding hd ħ_pos s_pos).G) • (expanding hd ħ_pos s_pos).T x := by
  have hG : 8 * Real.pi * (1 / (4 * ħ * s)) * (ħ * s / (2 * Real.pi)) = 1 := by field_simp; norm_num
  simp only [expanding, Horizons.G]
  rw [trace_comb (by omega), smul_add, smul_smul, smul_smul, add_sub_assoc, ← sub_smul]
  congr 2
  · linear_combination (-((d : ℝ) - 2) * shrink hd x) * hG
  · linear_combination (((d : ℝ) - 2) * shrink hd x * ((d - 3) / 2)) * hG

/-- **Dust at rest in flat space**, of density one. -/
def dust : Horizons (Fin d → ℝ) d where
  T _ := time d
  R _ := 0
  T_symm _ := isSymm_diagonal _
  R_symm _ := isSymm_zero
  bianchi α f h := by
    refine ⟨0, fun x => ?_⟩
    have e : α • time d + (0 : ℝ) • η d = (0 : ℝ) • time d + f x • η d := by simpa using h x
    simp [← (diagonal_entries (by omega) e).2]
  ħ := ħ
  s := s
  ħ_pos := ħ_pos
  s_pos := s_pos
  ψ := whole
  crossing _ _ _ := crossing 0 le_rfl
  second_law x k hk := by
    rw [recorded_crossing, mul_zero, on_time (by omega)]
    positivity
  area_counts x k hk := by simp [recorded_crossing, on]

/-- **THEOREM.** Every crossing wastes heat in it, and Einstein's equation fails for every `Λ`. -/
theorem dust_wastes : (∀ x k hk, 0 < (dust hd ħ_pos s_pos).waste x k hk) ∧
    ¬ ∃ Λ : ℝ, ∀ x, (dust hd ħ_pos s_pos).R x - (1 / 2 * (η d * (dust hd ħ_pos s_pos).R x).trace) • η d + Λ • η d =
      (8 * Real.pi * (dust hd ħ_pos s_pos).G) • (dust hd ħ_pos s_pos).T x := by
  have w : ∀ x k hk, 0 < (dust hd ħ_pos s_pos).waste x k hk := fun x k hk => by
    have h : ((dust hd ħ_pos s_pos).crossing x k hk).recorded = 0 := recorded_crossing 0 le_rfl
    rw [Horizons.waste, h, mul_zero, sub_zero]
    exact (on_time (by omega) k).symm ▸ time_pos (by omega) hk
  refine ⟨w, fun h => ?_⟩
  -- a ray of light: one step in time and one in space
  let o : Fin d := ⟨0, by omega⟩
  let i : Fin d := ⟨1, by omega⟩
  have hk : IsNull (Pi.single o 1 + Pi.single i 1 : Fin d → ℝ) := by
    refine ⟨?_, fun h0 => by simpa [o, i] using congrFun h0 o⟩
    simp [on, η, mulVec_add, dotProduct_add, o, i]
  exact (w 0 _ hk).ne' (((dust hd ħ_pos s_pos).einstein_iff_nothing_wasted hd).2 h 0 _ hk)

end

end DimensionalUnification.CoreExample

#print axioms DimensionalUnification.CoreExample.expanding_wastes_nothing
#print axioms DimensionalUnification.CoreExample.expanding_einstein
#print axioms DimensionalUnification.CoreExample.dust_wastes
