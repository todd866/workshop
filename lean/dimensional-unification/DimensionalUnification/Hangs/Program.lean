import DimensionalUnification.Hangs.Levels
import DimensionalUnification.Hangs.WholeRecord

/-!
# Loops inside loops: one way for a view, and undone in the whole

**One loop.** Two prime modes stay in a product state exactly when the frequencies of their levels add (`isProduct_iff`). Along the whole's own
evolution the phase of the level `n` runs at `log n`. Those rates add over primes, so the prime parts never act on each other. On one closed loop
the wave `n` turns at the rate `n`, and `p q` is not `p + q`. So one loop, seen through its prime parts, acts on itself.

* `free_isProduct`: along the evolution, two prime modes that start in a product state stay in one.
* `loop_isProduct_iff`: on one loop they are in a product state only when `(p - 1)(q - 1) t` is a multiple of `2π`. `loop_records`: half way to
  that, the two states of one mode go with orthogonal states of the other: maximal entanglement.
* `loop_closes`: after a full turn it is all undone. So one loop makes records and takes them back. It has no direction.

**Loops inside loops.** Now let one loop go round `N` times while another goes round once. A state here is a phase for every loop, each
fitting with the others (`Nested`). To **wind** it is to turn every loop on to `N` times its phase.

* `wind`: for all the loops together this can be undone (`wind` is one-to-one and onto).
* `view_cannot_unwind`: **for a view of any one loop it cannot**, however deep that loop lies. Two states that the view distinguishes are one to it
  afterwards.
* `remembers`: nothing is lost. After `k` windings the loop at the depth `N ^ k` stands where the first loop stood at the start.
* `forgets`: for the first loop itself what was there fades. Any harmonic of it, wound often enough, is orthogonal to any given one.
* `loop_stays_open`: **wind, move on by any `t`, and wind back. The loop does not close.** Moving on by `s` has become moving on by `s / N`.
* `any_readings`: any list of readings can be had. For each there is a state that gives them, one at each winding, and the rule is always the same.
  They are written in the state from the start.

So the direction is not a law of the whole. It is what a change that can be undone looks like from one loop: the way back goes through loops
that the view does not hold. Backwards the same is true, so the two directions differ only for a view.

This is a bridge to the solenoid, which is the natural extension of the maps `φ ↦ N φ` of a circle, and to the system of Bost and Connes (1995),
where the whole numbers act in this way.

**What is taken.** For the first half, that the wave `n` turns at the rate `n`: that choice of rates is the interaction. For the second,
that the loops are nested, and that they wind. A loop fits inside another only a whole number of times, but which `N`, and that it
happens at all, is put in.

**Not shown.** That the two halves are one motion: the records come from the turning of one loop, and the direction from winding. That
`Nested` is the whole of the prime modes. The two have the same indices, since winding takes the wave `n` to `N n` (`wind_wave`), as adding the
quanta of `N` does to a level (`Levels.level_mul`), but no map between them is given. That a reading changes what happens next, which a
program needs as well. And no energy is spoken of: a winding that adds quanta does not keep the energy `log n`.
-/

namespace DimensionalUnification.Program

open MeasureTheory Function
open DimensionalUnification.Whole DimensionalUnification.S0 DimensionalUnification.WholeRecord
open scoped ComplexConjugate

noncomputable section

/-! ## One loop -/

/-- Two prime modes, each at rest or with one quantum, all four levels alike. The level `n` has turned by `f n`. -/
def pair (p q : ℕ) (f : ℕ → ℝ) (a b : Fin 2) : ℂ := Complex.exp (f (p ^ a.val * q ^ b.val) * Complex.I) / 2

/-- The state of the two is a product: neither says anything of the other. -/
def IsProduct (v : Fin 2 → Fin 2 → ℂ) : Prop := ∃ x y : Fin 2 → ℂ, ∀ a b, v a b = x a * y b

theorem isProduct_iff {p q : ℕ} {f : ℕ → ℝ} :
    IsProduct (pair p q f) ↔ Complex.exp (((f 1 + f (p * q) - f p - f q : ℝ) : ℂ) * Complex.I) = 1 := by
  have e : ∀ x y : ℝ, Complex.exp (x * Complex.I) / 2 * (Complex.exp (y * Complex.I) / 2) = Complex.exp ((x + y : ℝ) * Complex.I) / 4 :=
    fun x y => by
      push_cast
      rw [add_mul, Complex.exp_add]
      ring
  have key : Complex.exp (((f 1 + f (p * q) - f p - f q : ℝ) : ℂ) * Complex.I) = 1 ↔
      Complex.exp ((f 1 + f (p * q) : ℝ) * Complex.I) = Complex.exp ((f p + f q : ℝ) * Complex.I) := by
    rw [← div_eq_one_iff_eq (Complex.exp_ne_zero _), ← Complex.exp_sub]
    push_cast
    ring_nf
  rw [key]
  constructor
  · rintro ⟨x, y, h⟩
    have h1 : pair p q f 0 0 * pair p q f 1 1 = pair p q f 1 0 * pair p q f 0 1 := by
      simp only [h]
      ring
    simp only [pair, Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_mul, mul_one, e] at h1
    exact (div_left_inj₀ (by norm_num)).mp h1
  · intro h
    refine ⟨fun a => pair p q f a 0, fun b => pair p q f 0 b / pair p q f 0 0, fun a b => ?_⟩
    have h0 : pair p q f 0 0 ≠ 0 := div_ne_zero (Complex.exp_ne_zero _) two_ne_zero
    rw [← mul_div_assoc, eq_div_iff h0]
    fin_cases a <;> fin_cases b
    · rfl
    · exact mul_comm _ _
    · rfl
    · simp only [pair, Fin.isValue, Fin.val_zero, pow_zero, pow_one, one_mul, mul_one, e]
      rw [add_comm (f (p * q)), h]

/-- **THEOREM.** Under the whole's own evolution a product state stays one. -/
theorem free_isProduct {p q : ℕ} (hp : p ≠ 0) (hq : q ≠ 0) (t : ℝ) : IsProduct (pair p q fun n => t * Real.log n) := by
  rw [isProduct_iff]
  have : t * Real.log (1 : ℕ) + t * Real.log ((p * q : ℕ)) - t * Real.log p - t * Real.log q = 0 := by
    rw [Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.mpr hp) (Nat.cast_ne_zero.mpr hq), Nat.cast_one, Real.log_one]
    ring
  rw [this, Complex.ofReal_zero, zero_mul, Complex.exp_zero]

/-- **THEOREM** (one loop acts on itself). On one loop they are in a product state only at whole turns of `(p - 1)(q - 1) t`. -/
theorem loop_isProduct_iff {p q : ℕ} {t : ℝ} :
    IsProduct (pair p q fun n => t * n) ↔ ∃ k : ℤ, ((p : ℝ) - 1) * (q - 1) * t = k * (2 * Real.pi) := by
  rw [isProduct_iff, Complex.exp_eq_one_iff]
  refine exists_congr fun k => ?_
  have e : t * ((1 : ℕ) : ℝ) + t * ((p * q : ℕ) : ℝ) - t * p - t * q = ((p : ℝ) - 1) * (q - 1) * t := by
    push_cast
    ring
  rw [e, ← mul_assoc, mul_left_inj' Complex.I_ne_zero]
  exact_mod_cast Iff.rfl

/-- **THEOREM** (a full record). Half way there, the two states of one mode go with orthogonal states of the other: maximal entanglement. -/
theorem loop_records {p q : ℕ} {t : ℝ} (h : ((p : ℝ) - 1) * (q - 1) * t = Real.pi) :
    ∑ b, pair p q (fun n => t * n) 1 b * conj (pair p q (fun n => t * n) 0 b) = 0 := by
  have e : ∀ x y : ℝ, Complex.exp (x * Complex.I) / 2 * conj (Complex.exp (y * Complex.I) / 2) =
      Complex.exp ((x - y : ℝ) * Complex.I) / 4 := fun x y => by
    rw [map_div₀, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat, div_mul_div_comm, ← Complex.exp_add]
    push_cast
    ring_nf
  rw [Fin.sum_univ_two]
  simp only [pair, Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_mul, mul_one, e]
  have h2 : t * ((p * q : ℕ) : ℝ) - t * q = (t * p - t * ((1 : ℕ) : ℝ)) + Real.pi := by
    rw [← h]
    push_cast
    ring
  rw [h2, Complex.ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I]
  ring

/-- **THEOREM** (and it closes). After a full turn every level is where it was: a revival. -/
theorem loop_closes (p q : ℕ) (t : ℝ) : pair p q (fun n => (t + 2 * Real.pi) * n) = pair p q fun n => t * n := by
  funext a b
  rw [pair, pair]
  congr 1
  refine Complex.exp_eq_exp_iff_exists_int.mpr ⟨(p ^ a.val * q ^ b.val : ℕ), ?_⟩
  push_cast
  ring

/-! ## Loops inside loops -/

/-- **A state of nested loops**: a phase for each loop. The loop `n` goes round once while the loop `m n` goes a part `1 / m` of the way. -/
abbrev Nested : Type := {x : ℕ+ → ModePhase // ∀ m n : ℕ+, (m : ℕ) • x (m * n) = x n}

/-- The states that lie along one line of values of `t`. -/
def line (t : ℝ) : Nested := ⟨fun n => ((t / (n : ℕ) : ℝ) : ModePhase), fun m n => by
  rw [← AddCircle.coe_nsmul, nsmul_eq_mul]
  congr 1
  have := m.ne_zero
  have := n.ne_zero
  push_cast
  field_simp⟩

/-- Every phase of the first loop is that of some state. -/
theorem every_view (φ : ModePhase) : ∃ x : Nested, x.1 1 = φ := by
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective φ
  exact ⟨line t, by simp [line]⟩

/-- **To wind**: every loop goes on to `N` times its phase. The whole can be wound back. -/
def wind (N : ℕ+) : Nested ≃ Nested where
  toFun x := ⟨fun n => (N : ℕ) • x.1 n, fun m n => by rw [smul_comm, x.2]⟩
  invFun x := ⟨fun n => x.1 (N * n), fun m n => by
    change (m : ℕ) • x.1 (N * (m * n)) = x.1 (N * n)
    rw [mul_left_comm, x.2]⟩
  left_inv x := Subtype.ext (funext fun n => x.2 N n)
  right_inv x := Subtype.ext (funext fun n => x.2 N n)

/-- Winding by `M` and then by `N` is winding by `N M`. So the primes make up every winding. -/
theorem wind_wind (M N : ℕ+) (x : Nested) : wind N (wind M x) = wind (N * M) x :=
  Subtype.ext (funext fun n => by
    change (N : ℕ) • (M : ℕ) • x.1 n = ((N * M : ℕ+) : ℕ) • x.1 n
    rw [smul_smul, PNat.mul_coe])

theorem wind_iterate (N : ℕ+) (k : ℕ) (x : Nested) (n : ℕ+) : ((wind N)^[k] x).1 n = (N : ℕ) ^ k • x.1 n := by
  induction k generalizing x with
  | zero => rw [iterate_zero, id, pow_zero, one_smul]
  | succ k ih =>
    rw [iterate_succ_apply, ih, pow_succ, mul_smul]
    rfl

/-- No clock is shared: winding takes `t` to `N t`. -/
theorem wind_line (N : ℕ+) (t : ℝ) : wind N (line t) = line (N * t) :=
  Subtype.ext (funext fun n => by
    change (N : ℕ) • ((t / (n : ℕ) : ℝ) : ModePhase) = _
    rw [← AddCircle.coe_nsmul, nsmul_eq_mul, ← mul_div_assoc]
    rfl)

/-- Winding takes the wave `n` of a loop to the wave `N n`. -/
theorem wind_wave (N n d : ℕ+) (x : Nested) : fourier (n : ℕ) ((wind N x).1 d) = fourier ((N * n : ℕ+) : ℕ) (x.1 d) := by
  have e : ((n : ℕ) : ℤ) * ((N : ℕ) : ℤ) = (((N * n : ℕ+) : ℕ) : ℤ) := by
    rw [PNat.mul_coe, Nat.cast_mul, mul_comm]
  change fourier ((n : ℕ) : ℤ) ((N : ℕ) • x.1 d) = _
  rw [fourier_apply, fourier_apply, ← natCast_zsmul, smul_smul, e]

/-- To move on by `s`. -/
def onward (s : ℝ) (x : Nested) : Nested := ⟨fun n => (line s).1 n + x.1 n, fun m n => by rw [smul_add, (line s).2, x.2]⟩

/-- Different values of `t` take a state to different states. -/
theorem onward_injective (x : Nested) : Injective fun s => onward s x := fun a b h => by
  obtain ⟨n, hn⟩ := exists_nat_gt |a - b|
  have hn0 : (0 : ℝ) < n := (abs_nonneg _).trans_lt hn
  have h1 : (((a / n : ℝ)) : ModePhase) = ((b / n : ℝ) : ModePhase) :=
    add_right_cancel (congrFun (congrArg Subtype.val h) ⟨n, Nat.cast_pos.mp hn0⟩)
  rw [← sub_eq_zero, ← AddCircle.coe_sub] at h1
  obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff _).mp h1
  rw [zsmul_eq_mul, ← sub_div, eq_div_iff hn0.ne'] at hk
  have hπ := Real.pi_gt_three
  have hk0 : k = 0 := by
    by_contra hne
    have h2 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hne
    have h3 : |a - b| = |(k : ℝ)| * (2 * Real.pi) * n := by
      rw [← hk, abs_mul, abs_mul, abs_of_pos Real.two_pi_pos, abs_of_pos hn0]
    have h4 : 1 ≤ |(k : ℝ)| * (2 * Real.pi) := by nlinarith
    have h5 := mul_le_mul_of_nonneg_right h4 hn0.le
    linarith
  rw [hk0, Int.cast_zero, zero_mul, zero_mul] at hk
  linarith

/-- **THEOREM** (the loop stays open). Wind, move on by `s`, and wind back. It comes to moving on by `s / N`, and that is not `s`. -/
theorem loop_stays_open (N : ℕ+) (s : ℝ) (x : Nested) :
    (wind N).symm (onward s (wind N x)) = onward (s / (N : ℕ)) x ∧
      (2 ≤ (N : ℕ) → s ≠ 0 → (wind N).symm (onward s (wind N x)) ≠ onward s x) := by
  have e : (wind N).symm (onward s (wind N x)) = onward (s / (N : ℕ)) x := by
    rw [Equiv.symm_apply_eq]
    refine Subtype.ext (funext fun n => ?_)
    change (line s).1 n + (N : ℕ) • x.1 n = (N : ℕ) • ((line (s / (N : ℕ))).1 n + x.1 n)
    have hl := congrFun (congrArg Subtype.val (wind_line N (s / (N : ℕ)))) n
    change (N : ℕ) • (line (s / (N : ℕ))).1 n = _ at hl
    rw [smul_add, hl, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr N.ne_zero)]
  refine ⟨e, fun hN hs h => hs ?_⟩
  have h1 : s / (N : ℕ) = s := onward_injective x (e.symm.trans h)
  have hN' : (2 : ℝ) ≤ (N : ℕ) := by exact_mod_cast hN
  rw [div_eq_iff (by positivity)] at h1
  have h2 : s * ((N : ℕ) - 1) = 0 := by linarith
  exact (mul_eq_zero.mp h2).resolve_right (by linarith)

/-- **THEOREM** (a view cannot unwind). Take a view of any one loop, however deep. Two states that differ to it are the same to it after winding. -/
theorem view_cannot_unwind {N : ℕ+} (hN : 2 ≤ (N : ℕ)) (d : ℕ+) : ∃ x y : Nested, x.1 d ≠ y.1 d ∧ (wind N x).1 d = (wind N y).1 d := by
  have hd : ((d : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr d.ne_zero
  have hN' : (2 : ℝ) ≤ (N : ℕ) := by exact_mod_cast hN
  have hπ := Real.pi_pos
  refine ⟨line (2 * Real.pi * (d : ℕ) / (N : ℕ)), line 0, ?_, ?_⟩
  · change ((2 * Real.pi * (d : ℕ) / (N : ℕ) / (d : ℕ) : ℝ) : ModePhase) ≠ ((0 / (d : ℕ) : ℝ) : ModePhase)
    rw [zero_div, show 2 * Real.pi * (d : ℕ) / (N : ℕ) / (d : ℕ) = 2 * Real.pi / (N : ℕ) by field_simp, AddCircle.coe_zero]
    intro h
    obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff _).mp h
    rw [zsmul_eq_mul, eq_div_iff (by positivity)] at hk
    have h1 : (k : ℝ) * (N : ℕ) = 1 := mul_right_cancel₀ (show 2 * Real.pi ≠ 0 by positivity) (by linarith)
    have h2 : k * ((N : ℕ) : ℤ) = 1 := by exact_mod_cast h1
    have := Int.eq_one_or_neg_one_of_mul_eq_one' h2
    omega
  · rw [wind_line, wind_line]
    change (((N : ℕ) * (2 * Real.pi * (d : ℕ) / (N : ℕ)) / (d : ℕ) : ℝ) : ModePhase) = (((N : ℕ) * 0 / (d : ℕ) : ℝ) : ModePhase)
    rw [mul_zero, zero_div, AddCircle.coe_zero, show (N : ℕ) * (2 * Real.pi * (d : ℕ) / (N : ℕ)) / (d : ℕ) = 2 * Real.pi by field_simp]
    exact AddCircle.coe_period _

/-- **THEOREM** (nothing is lost). After `k` windings the loop at the depth `N ^ k` stands where the first loop stood. -/
theorem remembers (N : ℕ+) (k : ℕ) (x : Nested) : ((wind N)^[k] x).1 (N ^ k) = x.1 1 := by
  have h := x.2 (N ^ k) 1
  rw [mul_one, PNat.pow_coe] at h
  rw [wind_iterate, h]

/-- **THEOREM** (a view forgets). Any harmonic of the first loop, wound often enough, is orthogonal to any given one. -/
theorem forgets {N : ℕ} (hN : 2 ≤ N) {a : ℤ} (ha : a ≠ 0) (b : ℤ) {k : ℕ} (hk : b.natAbs < k) :
    ∫ φ : ModePhase, fourier a (N ^ k • φ) * fourier b φ ∂AddCircle.haarAddCircle = 0 := by
  have hne : a * (N : ℤ) ^ k + b ≠ 0 := fun h => by
    have h1 : b.natAbs = a.natAbs * N ^ k := by
      rw [eq_neg_of_add_eq_zero_right h, Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
    have h2 : k < N ^ k := Nat.lt_pow_self (by omega)
    have h3 : 1 ≤ a.natAbs := Int.natAbs_pos.mpr ha
    nlinarith
  have e : ∀ φ : ModePhase, fourier a (N ^ k • φ) * fourier b φ = fourier (a * (N : ℤ) ^ k + b) φ := fun φ => by
    rw [fourier_add, fourier_apply, fourier_apply, fourier_apply, ← natCast_zsmul, smul_smul]
    push_cast
    rfl
  simp only [e]
  have := (orthonormal_fourier (T := 2 * Real.pi)).2 (i := 0) (j := a * (N : ℤ) ^ k + b) hne.symm
  have h := (ContinuousMap.inner_toLp AddCircle.haarAddCircle (fourier 0) (fourier (a * (N : ℤ) ^ k + b))).symm.trans this
  simpa using h

/-- **THEOREM** (any readings). For any list of readings there is a state whose first loop gives them, one at each winding. -/
theorem any_readings {N : ℕ+} (K : ℕ) (w : ℕ → ZMod N) :
    ∃ x : Nested, ∀ k < K, step N (((wind N)^[k] x).1 1) = w k := by
  have hπ := Real.pi_pos
  have hN : (0 : ℝ) < (N : ℕ) := Nat.cast_pos.mpr N.pos
  suffices h : ∃ φ : ModePhase, ∀ k < K, step N ((N : ℕ) ^ k • φ) = w k by
    obtain ⟨φ, hφ⟩ := h
    obtain ⟨x, rfl⟩ := every_view φ
    exact ⟨x, fun k hk => by rw [wind_iterate, hφ k hk]⟩
  induction K generalizing w with
  | zero => exact ⟨0, fun k hk => absurd hk k.not_lt_zero⟩
  | succ K ih =>
    obtain ⟨φ, hφ⟩ := ih fun k => w (k + 1)
    obtain ⟨u, ⟨h0, h1⟩, rfl⟩ : ∃ u ∈ Set.Ico (0 : ℝ) (0 + 2 * Real.pi), (u : ModePhase) = φ := by
      have := AddCircle.coe_image_Ico_eq (2 * Real.pi) 0
      exact (this.symm ▸ Set.mem_univ φ : φ ∈ _ '' _)
    set d : ℕ := (w 0).val with hd
    have back : (N : ℕ) • (((2 * Real.pi * d + u) / (N : ℕ) : ℝ) : ModePhase) = (u : ModePhase) := by
      rw [← AddCircle.coe_nsmul, nsmul_eq_mul, mul_div_cancel₀ _ hN.ne', AddCircle.coe_add,
        show 2 * Real.pi * d = d • (2 * Real.pi) by rw [nsmul_eq_mul, mul_comm], AddCircle.coe_nsmul, AddCircle.coe_period, smul_zero,
        zero_add]
    refine ⟨(((2 * Real.pi * d + u) / (N : ℕ) : ℝ) : ModePhase), fun k hk => ?_⟩
    rcases k with _ | k
    · rw [pow_zero, one_smul, step_coe]
      have fl : ⌊(2 * Real.pi * d + u) / (N : ℕ) * (N : ℕ) / (2 * Real.pi)⌋ = (d : ℤ) := by
        rw [div_mul_cancel₀ _ hN.ne', Int.floor_eq_iff, le_div_iff₀ (by positivity), div_lt_iff₀ (by positivity)]
        push_cast
        constructor <;> nlinarith
      rw [fl, hd, Int.cast_natCast, ZMod.natCast_zmod_val]
    · rw [pow_succ, mul_smul, back]
      exact hφ k (Nat.lt_of_succ_lt_succ hk)

end

end DimensionalUnification.Program

#print axioms DimensionalUnification.Program.loop_isProduct_iff
#print axioms DimensionalUnification.Program.loop_records
#print axioms DimensionalUnification.Program.view_cannot_unwind
#print axioms DimensionalUnification.Program.forgets
#print axioms DimensionalUnification.Program.loop_stays_open
#print axioms DimensionalUnification.Program.any_readings
