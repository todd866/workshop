import Mathlib

/-! RayLink. Passive splitting, contraction and minority timing.
Times and energies are normalised by packet length and incident packet energy.
The continuous exposure model and its interpretation are in CLOCK_RAY_LINK.md. -/
namespace RayLink

theorem passive {ι : Type*} [Fintype ι] (x : ι → ℝ) (m : ℝ)
    (h : ∑ i, (x i-m) = 0) :
    (∑ i, ((x i+m)/2)^2) + (3/4)*(∑ i, (x i-m)^2) = ∑ i, (x i)^2 := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  calc
    _ = ∑ i, ((x i)^2 - m*(x i-m)) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by rw [Finset.sum_sub_distrib, ← Finset.mul_sum, h, mul_zero, sub_zero]

theorem power_gap (m : ℝ) (hl : 0 ≤ m) (hu : m ≤ 1) :
    1/4 ≤ ((1+m)/2)^2-(m/2)^2 ∧
    ((1+m)/2)^2-(m/2)^2 ≤ 3/4 := by constructor <;> linarith

theorem first_crossing (A m d T : ℝ) (ha : 0 ≤ A) (ht : A ≤ d)
    (hd : d ≤ 1/4) (hm : m = 1) (he : A + m*(T-d) = 3/4) :
    d ≤ T ∧ T ≤ 1 := by
  subst m
  constructor <;> linarith

theorem contract (A B u v d : ℝ)
    (hu : A + (u-d) = 3/4) (hv : B + (v-d) = 3/4)
    (h : |A-B| ≤ 3/4*d) : |u-v| ≤ 3/4*d := by
  rw [abs_le] at h ⊢
  constructor <;> linarith

theorem pair_cost (d : ℝ) :
    d*(9/16)+(1-d)+d*(1/16) = 1-3/8*d := by ring

theorem pair_cut (d : ℝ) : 3/4 ≤ 1-3/8*d ↔ d ≤ 2/3 := by
  constructor <;> intro h <;> linarith

noncomputable def pairLag (d : ℝ) : ℝ :=
  if d ≤ 4/15 then d/2 else if d ≤ 4/7 then 59*d/48-7/36 else 32/9-16*d/3

theorem pair_bound (d : ℝ) (hl : 0 ≤ d) (hu : d ≤ 2/3) :
    0 ≤ pairLag d ∧ pairLag d ≤ 8/9*d ∧ pairLag d ≤ 32/63 := by
  unfold pairLag
  split_ifs <;> constructor <;> first | linarith | constructor <;> linarith

theorem jitter (a b u v : ℝ)
    (ha : 14751*Real.pi/20000 ≤ a) (hb : b ≤ 309981/310000*(16*Real.pi/21))
    (hu : 0 ≤ u) (hv : v ≤ Real.pi/80) : (b+v-(a+u))/4 < 3/100 := by
  linarith [Real.pi_lt_d2]

theorem tube (d y : ℝ) (h : d ≤ 1/4) (hy : y ≤ 3/4*d+3/100) :
    y ≤ 1/4 ∧ y-3/25 ≤ 3/4*(d-3/25) := by constructor <;> linarith

theorem iterated (d : ℕ → ℝ) (h : ∀ i, d (i+1) ≤ 3/4*d i+3/100) (n : ℕ) :
    d n ≤ 3/25+(3/4)^n*(d 0-3/25) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    linarith [h n]

theorem pair_tube (d y : ℝ) (h : y ≤ pairLag d + 3/100) (hl : 0 ≤ d) (hu : d ≤ 2/3) :
    y ≤ 2/3 ∧ y ≤ 8/9*d+3/100 := by
  obtain ⟨_,a,b⟩ := pair_bound d hl hu
  constructor <;> linarith

theorem shares (b d : ℝ) :
    d*((1-b)/2)^2 + (1-d) + d*((1+b)/2)^2 = 1-(1-b^2)*d/2 := by ring

theorem critical_fraction (b D : ℝ) (h : 2*(1-b^2)*D = 1) (hd : 0 < D) :
    3/4 < D*((2-b)/2)^2+1-D ↔ b^2+4*b < 2 := by
  have he : D*((2-b)/2)^2+1-D-3/4 = D*(2-b^2-4*b)/4 := by linarith
  constructor
  · intro ht
    by_contra! hl
    have := mul_nonpos_of_nonneg_of_nonpos hd.le (show 2-b^2-4*b ≤ 0 by linarith)
    linarith
  · intro hl
    have := mul_pos hd (show 0 < 2-b^2-4*b by linarith)
    linarith

theorem outlier (d : ℝ) : 3/4 ≤ 1-255*d/512 ↔ d ≤ 128/255 := by
  constructor <;> intro h <;> linarith

noncomputable def late (d : ℝ) : ℝ :=
  if d ≤ 256/799 then 23*d/32 else 1+(799*d-256)/289-(3/4+63*d/1024)

noncomputable def early (d : ℝ) : ℝ :=
  (if d ≤ 256/1023 then 3/4+1023*d/1024 else 1+(1023*d-256)/961) -
  (if d ≤ 256/735 then 3/4+735*d/1024 else 1+(735*d-256)/225)

theorem late_slope (d : ℝ) (h : 256/799 < d) :
    late d - d = (29649/17408)*(d-62720/168011) := by
  rw [late, ite_eq_right (not_le.mpr h)]
  ring

theorem late_boundary (d : ℝ) (hp : 0 < d) :
    late d < d ↔ d < 62720/168011 := by
  unfold late
  split <;> constructor <;> intro h <;> linarith

theorem late_growth (d : ℝ) (hp : 62720/168011 < d) :
    2*(d-62720/168011) ≤ late d-62720/168011 := by
  unfold late
  split <;> linarith

theorem early_contract (d : ℝ) (hl : 0 ≤ d) (hu : d ≤ 128/255) :
    |early d| ≤ d/2 := by
  unfold early
  split_ifs <;> rw [abs_le] <;> constructor <;> linarith

theorem matched_energy :
    (3:ℝ)/4 < 1-255/512*(9/20) ∧ (3:ℝ)/4 < 1-31/512*(9/20) := by norm_num

theorem early_joins : |early (9/20)| + 3/100 < 1/4 := by
  norm_num [early, abs_lt, abs_of_neg]

theorem late_fails : 128/255 < late (9/20) - 3/100 := by norm_num [late]

theorem core (d y : ℝ) (hd : d ≤ 1/5)
    (hy : y*(961/1024) ≤ 3/4*d) : y+3/100 ≤ 1/5 := by linarith

theorem core_ready (d : ℝ) (hd : d ≤ 1/5) :
    d+1/1024 < 3/4 ∧ 3/4 < (1-d)*(961/1024) := by constructor <;> linarith

/-- Changes in four port velocities with the block sum and setting fixed. -/
theorem silent_motion (x w : ℝ) :
    x/2 + (-x/2) + w/2 + (-w/2) = 0 ∧
    x/2 + (-x/2) - w/2 - (-w/2) = 0 ∧
    x/2 - (-x/2) = x ∧ w/2 - (-w/2) = w := by
  constructor <;> first | ring1 | (constructor <;> first | ring1 | (constructor <;> ring))

theorem silent_collective {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℝ) (h : H * H.transpose = (16 : ℝ) • (1 : Matrix ι ι ℝ))
    (w : ι → ℝ) :
    H.mulVec ((1/16 : ℝ) • H.transpose.mulVec w) = w := by
  rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, h, Matrix.smul_mulVec,
      Matrix.one_mulVec, smul_smul]
  norm_num

/-- A masked input can shift by pi to compensate a bit flip,
    at either sign of its Walsh coefficient, up to a whole turn. -/
theorem masked (rest x b s : ℝ) (hs : s = 1 ∨ s = -1) :
    ∃ k : ℤ, rest + s*(x+Real.pi) + (b+Real.pi) =
      rest + s*x + b + k*(2*Real.pi) := by
  rcases hs with h | h
  · exact ⟨1, by simp only [h, Int.cast_one]; ring⟩
  · exact ⟨0, by simp only [h, Int.cast_zero]; ring⟩

theorem distinct_rates {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℝ) (h : H * H.transpose = (16 : ℝ) • (1 : Matrix ι ι ℝ))
    (w v : ι → ℝ) (hne : w ≠ v) :
    (1/16 : ℝ) • H.transpose.mulVec w ≠ (1/16 : ℝ) • H.transpose.mulVec v := by
  intro he
  apply hne
  calc
    w = _ := (silent_collective H h w).symm
    _ = _ := congrArg H.mulVec he
    _ = v := silent_collective H h v

end RayLink
