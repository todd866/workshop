import Mathlib

/- Long-run selection in a three-site market with four inheritable strategies.
   The row coefficients use 960 units per expected child. -/
namespace RayToll
open Filter Topology
noncomputable section

abbrev Kind := Fin 4
abbrev Vec := Kind → ℝ

/-- Rows and columns in order B (independent), H (paired),
    S (independent receiver), R (paired receiver). -/
def reference (cheap : Bool) (p : Vec) : Vec :=
  ![1280*p 0 + 1408*p 1 + 1376*p 2 + 1376*p 3,
    1376*p 0 + 1440*p 1 + (if cheap then 1312 else 1440)*p 2 + 1528*p 3,
    1325*p 0 + (if cheap then 1541 else 1413)*p 1 + 1395*p 2 +
      (if cheap then 1525 else 1329)*p 3,
    1408*p 0 + 1352*p 1 + (if cheap then 1328 else 1524)*p 2 + 1440*p 3]

structure Run (cheap : Bool) where
  x : ℕ → Vec
  w : ℕ → Vec
  z : ℕ → ℝ
  nonneg : ∀ n i, 0 ≤ x n i
  unitSum : ∀ n, x n 0 + x n 1 + x n 2 + x n 3 = 1
  fit : ∀ n i, 0 < w n i ∧ w n i ≤ 1600
  model : ∀ n i, |w n i - reference cheap (x n) i| ≤ 4
  normPos : ∀ n, 0 < z n
  step : ∀ n i, x (n+1) i * z n = x n i * w n i

variable {c : Bool}

theorem persists (a : Run c) (i : Kind) (hi : 0 < a.x 0 i) (n : ℕ) :
    0 < a.x n i := by
  induction n with
  | zero => exact hi
  | succ n ih =>
    apply pos_of_mul_pos_left _ (a.normPos n).le
    rw [a.step]
    exact mul_pos ih (a.fit n i).1

theorem contracts (a : Run c) (i j : Kind) (hi : 0 < a.x 0 i) (n : ℕ)
    (gap : a.w n j + 10 ≤ a.w n i) :
    a.x (n+1) j / a.x (n+1) i ≤ (159/160) * (a.x n j / a.x n i) := by
  have h0 := persists a i hi n
  have h1 := persists a i hi (n+1)
  have hw : a.w n j ≤ (159/160)*a.w n i := by linarith [(a.fit n i).2]
  rw [← mul_div_assoc, div_le_div_iff₀ h1 h0]
  apply (mul_le_mul_iff_left₀ (a.normPos n)).mp
  calc
    _ = a.x n j * a.w n j * a.x n i := by rw [← a.step]; ring
    _ ≤ a.x n j * ((159/160)*a.w n i) * a.x n i :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw (a.nonneg n j)) h0.le
    _ = _ := by
      have h := a.step n i
      linear_combination -(159/160)*a.x n j * h

theorem vanishes (a : Run c) (i j : Kind) (hi : 0 < a.x 0 i)
    (gap : ∀ᶠ n in atTop, a.w n j + 10 ≤ a.w n i) :
    Tendsto (fun n => a.x n j) atTop (𝓝 0) := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 gap
  let r := fun n => a.x n j / a.x n i
  have bound (k : ℕ) : r (N+k) ≤ (159/160 : ℝ)^k * r N := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [← Nat.add_assoc, pow_succ', mul_assoc]
      exact (contracts a i j hi _ (hN _ (Nat.le_add_right N k))).trans
        (mul_le_mul_of_nonneg_left ih (by norm_num))
  have lim := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 159/160) (by norm_num : (159/160:ℝ) < 1)).mul_const (r N)
  rw [zero_mul] at lim
  apply (tendsto_add_atTop_iff_nat N).mp
  refine squeeze_zero (fun n => a.nonneg _ j) (fun n => ?_) lim
  rw [Nat.add_comm n N]
  apply le_trans _ (bound n)
  have ht : a.x (N+n) i ≤ 1 := by
    have hs := a.unitSum (N+n)
    have u := a.nonneg (N+n)
    fin_cases i <;> norm_num <;> linarith [u 0,u 1,u 2,u 3]
  exact le_div_self (a.nonneg _ j) (persists a i hi _) ht

theorem actualGap (a : Run c) (n : ℕ) (i j : Kind)
    (h : reference c (a.x n) j + 18 ≤ reference c (a.x n) i) :
    a.w n j + 10 ≤ a.w n i := by
  linarith [(abs_le.mp (a.model n i)).1,(abs_le.mp (a.model n j)).2]

/-- A low receiver fee selects S if present, including from arbitrarily small
    positive starting frequency. Opponents can be absent. -/
theorem cheapLimit (a : Run true) (hs : 0 < a.x 0 2) :
    Tendsto (fun n => a.x n 2) atTop (𝓝 1) := by
  have b := vanishes a 2 0 hs (by
    filter_upwards with n
    apply actualGap
    have u := a.nonneg n
    simp [reference]
    linarith [a.unitSum n, u 0, u 1, u 2, u 3])
  have smallB := b.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/10))
  have r := vanishes a 2 3 hs (by
    filter_upwards [smallB] with n hn
    apply actualGap
    have u := a.nonneg n
    simp [reference]
    linarith [a.unitSum n, u 0, u 1, u 2, u 3])
  have smallR := r.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/10))
  have h := vanishes a 2 1 hs (by
    filter_upwards [smallB, smallR] with n hn hr
    apply actualGap
    have u := a.nonneg n
    simp [reference]
    linarith [a.unitSum n, u 0, u 1, u 2, u 3])
  have t := ((b.add h).add r).const_sub 1
  simp only [add_zero, sub_zero] at t
  apply t.congr'
  filter_upwards with n
  linarith [a.unitSum n]

/-- With the larger fee, the paired founder without a receiver wins. -/
theorem dearLimit (a : Run false) (hh : 0 < a.x 0 1) :
    Tendsto (fun n => a.x n 1) atTop (𝓝 1) := by
  have b := vanishes a 1 0 hh (by
    filter_upwards with n
    apply actualGap
    have u := a.nonneg n
    simp [reference]
    linarith [a.unitSum n, u 0, u 1, u 2, u 3])
  have s := vanishes a 1 2 hh (by
    filter_upwards with n
    apply actualGap
    have u := a.nonneg n
    simp [reference]
    linarith [a.unitSum n, u 0, u 1, u 2, u 3])
  have smallB := b.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/10))
  have smallS := s.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/10))
  have r := vanishes a 1 3 hh (by
    filter_upwards [smallB, smallS] with n hn hs
    apply actualGap
    have u := a.nonneg n
    simp [reference]
    linarith [a.unitSum n, u 0, u 1, u 2, u 3])
  have t := ((b.add s).add r).const_sub 1
  simp only [add_zero, sub_zero] at t
  apply t.congr'
  filter_upwards with n
  linarith [a.unitSum n]

/-- The exact reference model has a trajectory from every population. -/
def Pop := {p : Vec // (∀ i, 0 ≤ p i) ∧ p 0 + p 1 + p 2 + p 3 = 1}

theorem bounds (cheap : Bool) (p : Pop) (i : Kind) :
    0 < reference cheap p.val i ∧ reference cheap p.val i ≤ 1600 := by
  have u := p.property.1
  have t := p.property.2
  cases cheap <;> fin_cases i <;> norm_num [reference] <;>
    constructor <;> linarith only [t, u 0, u 1, u 2, u 3]

def yieldAt (cheap : Bool) (p : Pop) (i : Kind) :=
  p.val i * reference cheap p.val i

def total (cheap : Bool) (p : Pop) :=
  yieldAt cheap p 0 + yieldAt cheap p 1 + yieldAt cheap p 2 + yieldAt cheap p 3

theorem totalPositive (cheap : Bool) (p : Pop) : 0 < total cheap p := by
  have h (i : Kind) := mul_nonneg (p.property.1 i) (bounds cheap p i).1.le
  have t := p.property.2
  have one : 0 < p.val 0 ∨ 0 < p.val 1 ∨ 0 < p.val 2 ∨ 0 < p.val 3 := by
    by_contra! k
    linarith
  unfold total yieldAt
  rcases one with h0|h1|h2|h3
  · linarith only [mul_pos h0 (bounds cheap p 0).1,h 1,h 2,h 3]
  · linarith only [mul_pos h1 (bounds cheap p 1).1,h 0,h 2,h 3]
  · linarith only [mul_pos h2 (bounds cheap p 2).1,h 0,h 1,h 3]
  · linarith only [mul_pos h3 (bounds cheap p 3).1,h 0,h 1,h 2]

def nextPop (cheap : Bool) (p : Pop) : Pop := by
  refine ⟨fun i => yieldAt cheap p i / total cheap p, ?_, ?_⟩
  · intro i
    exact div_nonneg (mul_nonneg (p.property.1 i) (bounds cheap p i).1.le)
      (totalPositive cheap p).le
  · simp only [← add_div]
    exact div_self (totalPositive cheap p).ne'

def generation (cheap : Bool) (p : Pop) : ℕ → Pop
  | 0 => p
  | n+1 => nextPop cheap (generation cheap p n)

def exactRun (cheap : Bool) (p : Pop) : Run cheap where
  x n := (generation cheap p n).val
  w n := reference cheap (generation cheap p n).val
  z n := total cheap (generation cheap p n)
  nonneg n := (generation cheap p n).property.1
  unitSum n := (generation cheap p n).property.2
  fit n := bounds cheap (generation cheap p n)
  model _ _ := by norm_num
  normPos n := totalPositive cheap (generation cheap p n)
  step n i := by
    change yieldAt cheap (generation cheap p n) i / total cheap (generation cheap p n) *
      total cheap (generation cheap p n) = yieldAt cheap (generation cheap p n) i
    exact div_mul_cancel₀ _ (totalPositive cheap _).ne'

theorem fromSameStart (p : Pop) (hs : 0 < p.val 2) (hh : 0 < p.val 1) :
    Tendsto (fun n => (generation true p n).val 2) atTop (𝓝 1) ∧
    Tendsto (fun n => (generation false p n).val 1) atTop (𝓝 1) :=
  ⟨cheapLimit (exactRun true p) hs, dearLimit (exactRun false p) hh⟩

/-- Expected offspring surplus of a rare independent receiver in a paired
    resident population, times 120. Here v is the timely response probability. -/
def invasion (cheap : Bool) (v : ℝ) : ℝ :=
  37*v - 6*v^2 - 3*v^3 - (if cheap then 4 else 20)

theorem rareSurplus (cheap : Bool) (v : ℝ) :
    (3/5)*((3-(1-v)^2*(4+v)/12)/2) +
    (2/5)*(if cheap then (5+v)/3 else (4+v)/3) - 3/2 =
    invasion cheap v / 120 := by
  cases cheap <;> norm_num [invasion] <;> ring

theorem increasing (cheap : Bool) (u v : ℝ) (hu : 0 ≤ u) (hv : v ≤ 1)
    (h : u < v) : invasion cheap u < invasion cheap v := by
  have p : 0 < 37 - 6*(u+v) - 3*(u^2+u*v+v^2) := by nlinarith [sq_nonneg (u-v)]
  unfold invasion
  linarith [mul_pos (sub_pos.mpr h) p]

theorem crossover (cheap : Bool) :
    ∃! v : ℝ, v ∈ Set.Icc (0:ℝ) 1 ∧ invasion cheap v = 0 := by
  have hc : Continuous (invasion cheap) := by unfold invasion; fun_prop
  obtain ⟨v, hv, hz⟩ := intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 1)
    hc.continuousOn (show (0:ℝ) ∈ Set.Icc (invasion cheap 0) (invasion cheap 1) by
      cases cheap <;> norm_num [invasion])
  refine ⟨v, ⟨hv,hz⟩, ?_⟩
  rintro u ⟨hu,hu0⟩
  rcases lt_trichotomy u v with h|h|h
  · linarith [increasing cheap _ _ hu.1 hv.2 h]
  · exact h
  · linarith [increasing cheap _ _ hv.1 hu.2 h]

theorem rootBounds :
    invasion true (110185/1000000) < 0 ∧ 0 < invasion true (110186/1000000) ∧
    invasion false (623122/1000000) < 0 ∧ 0 < invasion false (623123/1000000) := by
  norm_num [invasion]

end
end RayToll
