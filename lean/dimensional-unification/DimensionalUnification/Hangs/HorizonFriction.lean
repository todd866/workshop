import DimensionalUnification.Hangs.HorizonZeta

/-!
# A horizon that obeys eigenstate thermalisation decoheres a body steadily

`HorizonZeta` took the strength of a transition to be the product of two populations, and then the rate went to zero. Here that is replaced by the
rule that is standard for a thermal system, the eigenstate thermalisation hypothesis (Deutsch 1991, Srednicki 1994): **matrix elements are smooth in
the energies**. For the coupling of the horizon, the squared matrix element between the levels `n` and `m` depends on how far apart they are, and is
divided by the density of levels there. The levels near `n` lie `1/n` apart, so each gets a fraction in `1/√(mn)`. This is `ETH`. Only bounds are
asked for.
* `fluctuation_dissipation`: **the thermal factor is not put in.** For every pair of levels, the fluctuation is the dissipation times `coth(πω/κ)`.
  That is the factor that `HorizonDecoherence.friction` took from physics. Here it comes from the thermal state of the whole.
* `decoherence_le_linear`: the decoherence grows no faster than the time, at any `β > 1`, by one bound for all.
* `decoherence_linear_long`: **it grows at least so fast, with a rate that does not vanish**, for as long as `log(T + 1) + 1 ≤ ζ(β)/2`. So the
  decoherence is steady for a time exponential in `ζ(β)`, which near `β = 1` is the mean energy of the whole, nearly.
* `decoherence_linear_own`: as `β` comes down to `1`, that is so at every time.
* `unbounded_iff`: at a fixed `β > 1`, the decoherence passes every bound exactly when `β ≤ 2`.
* `plain`: there is such a coupling.

**What this says.** A horizon at the whole's own temperature decoheres a body at a steady rate, in proportion to its response at low frequency.
Nothing else is needed for the steadiness, or for the thermal factor. The size of the response, `g`, is friction. It is still put in here.
`HorizonDissipation` works out what friction a horizon has.

**What is known already.** For fields at a horizon: the steady rate, and that it is friction times temperature (arXiv:2405.00804, arXiv:2405.02227).
Eigenstate thermalisation, and the fluctuation-dissipation relation, are standard. New here, as far as we have searched, is that the prime whole
does it, at its own temperature and for how long.

**What is taken.** All that `HorizonDecoherence` takes. That a horizon couples to the levels jointly, and obeys `ETH`. **The power in `1/√(mn)`
decides the result.** It is the one for which each level responds about as strongly as any other. With a higher power the rate would go to zero as
`β` comes to `1`, and with a lower one it would grow without bound.

**What is not shown.** Why a horizon couples to modes jointly: for that see `HorizonDecoherence`. The size of `g`, and so any number. At a fixed `β
> 1` the decoherence falls below a steady one in the end, as `T^(2 - β)`: that is worked out by hand and tested in numbers, not proved here.
-/

namespace DimensionalUnification.HorizonFriction

open MeasureTheory Filter Topology Set
open DimensionalUnification.HorizonDecoherence DimensionalUnification.Temperature DimensionalUnification.HorizonZeta
open DimensionalUnification.Levels
open scoped ENNReal

noncomputable section

/-- **NAMED ASSUMPTION** (eigenstate thermalisation). `R m n` is the squared matrix element of the coupling between the levels `m` and `n`. It is at
most `G` divided by the density of levels there, it is at least `g` so divided for levels nearer than `near`, and there is none beyond `far`. -/
structure ETH where
  R : ℕ → ℕ → ℝ
  symm : ∀ m n, R m n = R n m
  nonneg : ∀ m n, 0 ≤ R m n
  (g G near far : ℝ)
  g_pos : 0 < g
  near_pos : 0 < near
  far_nonneg : 0 ≤ far
  upper : ∀ m n : ℕ, R m n ≤ G / Real.sqrt (m * n)
  lower : ∀ m n : ℕ, 0 < m → 0 < n → m ≠ n → |rate m n| ≤ near → g / Real.sqrt (m * n) ≤ R m n
  beyond : ∀ m n : ℕ, far < |rate m n| → R m n = 0

variable {β : ℝ} (A : ETH)

/-! ## The thermal factor is not put in -/

theorem share_ratio {m n : ℕ} (hm : 0 < m) (hn : 0 < n) : share β n = Real.exp (β * rate m n) * share β m := by
  rw [share, share, weight_eq β hn, weight_eq β hm, ← mul_div_assoc, ← Real.exp_add, rate]
  congr 2
  ring

/-- **THEOREM** (fluctuation and dissipation). From the level `n` up to the level `m` the horizon absorbs, and from `m` down to `n` it emits. `ω` is
the frequency of the transition on the clock of a horizon of surface gravity `κ`, for the state at `β`. -/
theorem fluctuation_dissipation (h : 0 < β) {κ : ℝ} (hκ : 0 < κ) {m n : ℕ} (hn : 0 < n) (hmn : n < m) :
    let ω := κ / (2 * Real.pi) * (β * rate m n)
    share β n * A.R m n + share β m * A.R n m =
      (share β n * A.R m n - share β m * A.R n m) * (Real.cosh (Real.pi * ω / κ) / Real.sinh (Real.pi * ω / κ)) := by
  intro ω
  have hπ := Real.pi_pos
  have hr : 0 < rate m n := sub_pos.2 (Real.log_lt_log (by exact_mod_cast hn) (by exact_mod_cast hmn))
  have e : Real.pi * ω / κ = β * rate m n / 2 := by simp only [ω]; field_simp
  have hs : 0 < Real.sinh (β * rate m n / 2) := Real.sinh_pos_iff.2 (by positivity)
  have e2 : Real.exp (β * rate m n) = Real.exp (β * rate m n / 2) * Real.exp (β * rate m n / 2) := by rw [← Real.exp_add]; ring_nf
  have e3 : Real.exp (β * rate m n / 2) * Real.exp (-(β * rate m n / 2)) = 1 := by rw [← Real.exp_add]; simp
  rw [e, ← mul_div_assoc, eq_div_iff hs.ne', A.symm n m, share_ratio (β := β) (hn.trans hmn) hn, e2, Real.sinh_eq, Real.cosh_eq]
  linear_combination -(share β m * A.R m n * Real.exp (β * rate m n / 2)) * e3

/-! ## The decoherence -/

/-- The noise spectrum of the horizon: transitions from the level `x.1`, with its population, to the level `x.2`. -/
def noise (β : ℝ) : Measure ℝ := Measure.sum fun x : ℕ × ℕ =>
  (if x.2 = x.1 then 0 else ENNReal.ofReal (share β x.1) * ENNReal.ofReal (A.R x.2 x.1)) • Measure.dirac (rate x.2 x.1)

instance : SFinite (noise A β) := by unfold noise; infer_instance

/-- The contribution of one level. -/
def one (f : ℝ → ℝ≥0∞) (n m : ℕ) : ℝ≥0∞ := if m = n then 0 else ENNReal.ofReal (A.R m n) * f (rate m n)

theorem lintegral_noise (f : ℝ → ℝ≥0∞) : ∫⁻ ω, f ω ∂(noise A β) = ∑' n, ENNReal.ofReal (share β n) * ∑' m, one A f n m := by
  rw [noise, lintegral_sum_measure, tsum_prod']
  refine tsum_congr fun n => ?_
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun m => ?_
  rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul, one]
  split_ifs
  · simp
  · rw [mul_assoc]

theorem tsum_share (h : 1 < β) : ∑' n, ENNReal.ofReal (share β n) = 1 := by
  rw [← ENNReal.ofReal_tsum_of_nonneg (share_nonneg h) (hasSum_share h).summable, (hasSum_share h).tsum_eq, ENNReal.ofReal_one]

/-- Up from `n` or down from it. -/
def side (n : ℕ) : Bool × ℕ → ℕ
  | (true, k) => n + k
  | (false, k) => n - k

theorem side_surjective (n : ℕ) : Function.Surjective (side n) := fun m => by
  rcases le_total n m with h | h
  · exact ⟨(true, m - n), by rw [side, Nat.add_sub_cancel' h]⟩
  · exact ⟨(false, n - m), by rw [side, Nat.sub_sub_self h]⟩

theorem around {n : ℕ} {f v : ℕ → ℝ≥0∞} (up : ∀ k, f (n + k) ≤ v k) (down : ∀ k, f (n - k) ≤ v k) : ∑' m, f m ≤ 2 * ∑' k, v k := by
  refine (tsum_le_tsum_comp_of_surjective (side_surjective n) f).trans ?_
  rw [tsum_prod', tsum_bool, two_mul]
  exact add_le_add (tsum_le_tsum down) (tsum_le_tsum up)

theorem one_zero (f : ℝ → ℝ≥0∞) (n : ℕ) : one A f n 0 = 0 := by
  have : A.R 0 n = 0 := le_antisymm (by simpa using A.upper 0 n) (A.nonneg 0 n)
  simp [one, this]

/-- Two levels within reach are at least so far apart, and have at most so large a matrix element. -/
theorem in_reach {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hr : |rate m n| ≤ A.far) :
    |(m : ℝ) - n| / (n * Real.exp A.far) ≤ |rate m n| ∧ A.R m n ≤ A.G * Real.exp A.far / n := by
  have m0 : (0 : ℝ) < m := by exact_mod_cast hm
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have e1 : 1 ≤ Real.exp A.far := Real.one_le_exp A.far_nonneg
  have hmn : (m : ℝ) = n * Real.exp (rate m n) := by
    rw [rate, Real.exp_sub, Real.exp_log m0, Real.exp_log n0]; field_simp
  have up : (m : ℝ) ≤ n * Real.exp A.far := by
    rw [hmn]; gcongr; exact (le_abs_self _).trans hr
  have down : (n : ℝ) ≤ m * Real.exp A.far := by
    rw [hmn, mul_assoc, ← Real.exp_add]
    exact le_mul_of_one_le_right n0.le (Real.one_le_exp (by linarith [(abs_le.1 hr).1]))
  refine ⟨?_, ?_⟩
  · rcases le_total n m with h | h
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
      have := le_rate (k := k) hn
      rw [abs_of_nonneg (by push_cast; linarith [k.cast_nonneg (α := ℝ)])]
      refine le_trans ?_ (this.trans (le_abs_self _))
      push_cast at up ⊢
      rw [add_sub_cancel_left]
      gcongr
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
      have := le_rate (k := k) hm
      rw [abs_sub_comm, abs_of_nonneg (by push_cast; linarith [k.cast_nonneg (α := ℝ)]), show rate m (m + k) = -rate (m + k) m by unfold rate; ring,
        abs_neg]
      refine le_trans ?_ (this.trans (le_abs_self _))
      push_cast at n0 ⊢
      rw [add_sub_cancel_left]
      gcongr
      exact le_mul_of_one_le_right n0.le e1
  · have hG : 0 ≤ A.G := by
      have := (A.nonneg m n).trans (A.upper m n)
      by_contra hc
      exact absurd this (not_le.2 (div_neg_of_neg_of_pos (not_le.1 hc) (Real.sqrt_pos.2 (by positivity))))
    refine (A.upper m n).trans ?_
    have hs : (n : ℝ) / Real.exp A.far ≤ Real.sqrt (m * n) := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [div_pow, div_le_iff₀ (by positivity)]
      nlinarith [mul_pos m0 n0, mul_nonneg (mul_pos m0 n0).le (by positivity : 0 ≤ Real.exp A.far), mul_le_mul_of_nonneg_left down n0.le]
    calc A.G / Real.sqrt (m * n) ≤ A.G / (n / Real.exp A.far) := by gcongr
      _ = _ := by field_simp

/-! ## No faster than the time -/

/-- The response at a frequency with a given lower bound is at most so large. The bound is a difference, so it telescopes. -/
theorem response_le_diff {a T ω : ℝ} {k : ℕ} (ha : 0 < a) (hT : 0 ≤ T) (hk : 0 < k) (h : 2 * k / a ≤ |ω|) :
    response ω T ≤ 4 * a * T * (a / (a + T * ((k - 1 : ℕ) : ℝ)) - a / (a + T * k)) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have j0 : (0 : ℝ) ≤ j := j.cast_nonneg
  rw [Nat.succ_sub_one]
  push_cast at h ⊢
  have p1 : 0 < a + T * j := by positivity
  have p2 : 0 < a + T * (j + 1) := by positivity
  have hω : 0 < |ω| := lt_of_lt_of_le (by positivity) h
  have e : 4 * a * T * (a / (a + T * j) - a / (a + T * (j + 1))) = 4 * (a * T) ^ 2 / ((a + T * j) * (a + T * (j + 1))) := by
    field_simp
    ring
  rw [e, le_div_iff₀ (by positivity)]
  have b1 : response ω T ≤ T ^ 2 := by
    rw [response, mul_pow]
    exact mul_le_of_le_one_right (sq_nonneg _) (by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (Real.abs_sinc_le_one _))
  have b2 : response ω T * (j + 1) ^ 2 ≤ a ^ 2 := by
    have h2 : (2 * ((j : ℝ) + 1)) ^ 2 ≤ (|ω| * a) ^ 2 := pow_le_pow_left₀ (by positivity) ((div_le_iff₀ ha).1 h) 2
    rw [mul_pow |ω|, sq_abs] at h2
    have h3 : response ω T * ω ^ 2 ≤ 4 := by
      rw [response_of_ne (abs_pos.1 hω), div_mul_cancel₀ _ (by have := abs_pos.1 hω; positivity)]
      nlinarith [Real.sin_sq_le_one (ω * T / 2)]
    nlinarith [response_nonneg ω T, mul_le_mul_of_nonneg_left h2 (response_nonneg ω T), mul_le_mul_of_nonneg_right h3 (sq_nonneg a)]
  have p0 := response_nonneg ω T
  have c1 : (a + T * j) * (a + T * (j + 1)) ≤ (a + T * (j + 1)) ^ 2 := by nlinarith
  have c2 : (a + T * (j + 1)) ^ 2 ≤ 2 * a ^ 2 + 2 * (T * (j + 1)) ^ 2 := by nlinarith [sq_nonneg (a - T * (j + 1))]
  calc response ω T * ((a + T * j) * (a + T * (j + 1))) ≤ response ω T * (2 * a ^ 2 + 2 * (T * (j + 1)) ^ 2) := by gcongr; exact c1.trans c2
    _ = 2 * (response ω T * a ^ 2) + 2 * T ^ 2 * (response ω T * (j + 1) ^ 2) := by ring
    _ ≤ 2 * (T ^ 2 * a ^ 2) + 2 * T ^ 2 * a ^ 2 := by gcongr
    _ = _ := by ring

theorem tsum_diff_le {c : ℝ} (hc : 0 ≤ c) {ψ : ℕ → ℝ} (anti : Antitone ψ) (h0 : ψ 0 ≤ 1) (hψ : ∀ k, 0 ≤ ψ k) :
    ∑' k, ENNReal.ofReal (c * (ψ (k - 1) - ψ k)) ≤ ENNReal.ofReal c := by
  have t0 : ∀ k, 0 ≤ c * (ψ (k - 1) - ψ k) := fun k => mul_nonneg hc (sub_nonneg.2 (anti (Nat.sub_le k 1)))
  have s : ∀ N, ∑ k ∈ Finset.range (N + 1), c * (ψ (k - 1) - ψ k) = c * (ψ 0 - ψ N) := fun N => by
    induction N with
    | zero => simp
    | succ N ih => rw [Finset.sum_range_succ, ih, Nat.add_sub_cancel]; ring
  refine ENNReal.tsum_le_of_sum_range_le fun N => ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun k _ => t0 k]
  refine ENNReal.ofReal_le_ofReal ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono N.le_succ) fun k _ _ => t0 k).trans ?_)
  rw [s]
  nlinarith [hψ N]

theorem level_le {n : ℕ} (hn : 0 < n) {T : ℝ} (hT : 0 ≤ T) :
    ∑' m, one A (fun ω => ENNReal.ofReal (response ω T)) n m ≤ ENNReal.ofReal (16 * A.G * Real.exp A.far ^ 2 * T) := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  let a := 2 * n * Real.exp A.far
  have ha : 0 < a := by positivity
  have hG : 0 ≤ A.G := by
    have := (A.nonneg 1 1).trans (A.upper 1 1)
    simpa using this
  let ψ : ℕ → ℝ := fun k => a / (a + T * k)
  let c := A.G * Real.exp A.far / n * (4 * a * T)
  have term : ∀ m k : ℕ, (m : ℝ) - n = k ∨ (n : ℝ) - m = k → one A (fun ω => ENNReal.ofReal (response ω T)) n m ≤
      ENNReal.ofReal (c * (ψ (k - 1) - ψ k)) := fun m k hk => by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [one_zero]; exact zero_le
    by_cases e : m = n
    · simp [one, e]
    rw [one, ite_eq_right e]
    by_cases hr : |rate m n| ≤ A.far
    · obtain ⟨h1, h2⟩ := in_reach A hm hn hr
      have habs : |(m : ℝ) - n| = k := by
        rcases hk with hk | hk
        · rw [hk, abs_of_nonneg k.cast_nonneg]
        · rw [abs_sub_comm, hk, abs_of_nonneg k.cast_nonneg]
      have k0 : 0 < k := Nat.pos_of_ne_zero fun h0 => e (by
        rw [h0, Nat.cast_zero, abs_eq_zero, sub_eq_zero] at habs
        exact_mod_cast habs)
      rw [habs] at h1
      have h3 := response_le_diff ha hT k0 (ω := rate m n) (by refine le_trans (le_of_eq ?_) h1; simp only [a]; field_simp)
      rw [← ENNReal.ofReal_mul (A.nonneg m n)]
      refine ENNReal.ofReal_le_ofReal ?_
      calc A.R m n * response (rate m n) T ≤ A.G * Real.exp A.far / n * (4 * a * T * (ψ (k - 1) - ψ k)) := by
            gcongr
            exact response_nonneg _ _
        _ = _ := by simp only [c]; ring
    · rw [A.beyond m n (not_le.1 hr)]
      simp
  refine (around (v := fun k => ENNReal.ofReal (c * (ψ (k - 1) - ψ k))) (fun k => term _ k (Or.inl (by push_cast; ring))) fun k => ?_).trans ?_
  · rcases le_total k n with h | h
    · exact term _ k (Or.inr (by rw [Nat.cast_sub h]; ring))
    · rw [Nat.sub_eq_zero_of_le h, one_zero]; exact zero_le
  · have anti : Antitone ψ := fun i j hij => by
      have : (i : ℝ) ≤ j := by exact_mod_cast hij
      simp only [ψ]
      gcongr
    refine (mul_le_mul_right (tsum_diff_le (by positivity) anti (by simp [ψ, ha.ne']) fun k => by positivity) 2).trans (le_of_eq ?_)
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    simp only [c, a]
    field_simp
    ring

/-- **THEOREM** (no faster than the time). One bound for all `β > 1` and all times. -/
theorem decoherence_le_linear (h : 1 < β) {T : ℝ} (hT : 0 ≤ T) : decoherence (noise A β) T ≤ ENNReal.ofReal (16 * A.G * Real.exp A.far ^ 2 * T) := by
  rw [decoherence, lintegral_noise]
  calc _ ≤ ∑' n, ENNReal.ofReal (share β n) * ENNReal.ofReal (16 * A.G * Real.exp A.far ^ 2 * T) := tsum_le_tsum fun n => by
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · simp [share_zero h]
        · exact mul_le_mul_right (level_le A hn hT) _
    _ = _ := by rw [ENNReal.tsum_mul_right, tsum_share h, one_mul]

/-! ## As fast as the time -/

/-- A level that lies close enough to its neighbours contributes at least so much. -/
theorem le_level {n : ℕ} {T : ℝ} (hT : Real.pi ≤ T) (hT' : Real.pi / A.near ≤ T) (hn : T ≤ n) :
    ENNReal.ofReal (A.g * T / Real.pi) ≤ ∑' m, one A (fun ω => ENNReal.ofReal (response ω T)) n m := by
  have hπ := Real.pi_pos
  have T0 : 0 < T := hπ.trans_le hT
  have n0 : (0 : ℝ) < n := T0.trans_le hn
  have hn0 : 0 < n := by exact_mod_cast n0
  have hg := A.g_pos
  let x := Real.pi * n / T
  have x1 : 1 ≤ x := by rw [le_div_iff₀ T0]; nlinarith [Real.pi_gt_three]
  let K := ⌊x⌋₊
  have Kx : (K : ℝ) ≤ x := Nat.floor_le (by positivity)
  have xK : x / 2 ≤ K := by
    have h1 := Nat.lt_floor_add_one x
    have h2 : (1 : ℝ) ≤ K := by exact_mod_cast Nat.one_le_floor_iff _ |>.2 x1
    linarith
  let c := A.g / (2 * n) * (2 / Real.pi * T) ^ 2
  have term : ∀ j ∈ Finset.range K, ENNReal.ofReal c ≤ one A (fun ω => ENNReal.ofReal (response ω T)) n (n + (j + 1)) := fun j hj => by
    have jK : ((j + 1 : ℕ) : ℝ) ≤ K := by exact_mod_cast Finset.mem_range.1 hj
    have j0 : (0 : ℝ) < (j + 1 : ℕ) := by positivity
    have r0 : 0 < rate (n + (j + 1)) n := lt_of_lt_of_le (by positivity) (le_rate (k := j + 1) hn0)
    have r1 : rate (n + (j + 1)) n ≤ Real.pi / T := by
      have h2 : (0 : ℝ) < n + (j + 1 : ℕ) := by positivity
      have := Real.log_le_sub_one_of_pos (div_pos h2 n0)
      rw [Real.log_div h2.ne' n0.ne'] at this
      rw [rate, Nat.cast_add]
      refine this.trans ?_
      rw [add_div, div_self n0.ne', add_sub_cancel_left, div_le_div_iff₀ n0 T0]
      calc ((j + 1 : ℕ) : ℝ) * T ≤ x * T := by gcongr; exact jK.trans Kx
        _ = Real.pi * n := by simp only [x]; field_simp
    have near : |rate (n + (j + 1)) n| ≤ A.near := by
      rw [abs_of_pos r0]
      refine r1.trans ?_
      rw [div_le_iff₀ T0, ← div_le_iff₀' A.near_pos]
      exact hT'
    have low := A.lower (n + (j + 1)) n (by omega) hn0 (by omega) near
    have jn : ((j + 1 : ℕ) : ℝ) ≤ n := by
      refine jK.trans (Kx.trans ?_)
      rw [div_le_iff₀ T0, mul_comm]
      gcongr
    have hs : Real.sqrt (((n + (j + 1) : ℕ) : ℝ) * n) ≤ 2 * n := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      rw [Nat.cast_add]
      nlinarith
    rw [one, ite_eq_right (by omega), ← ENNReal.ofReal_mul (A.nonneg _ _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h3 : A.g / (2 * n) ≤ A.R (n + (j + 1)) n := le_trans (by gcongr) low
    exact mul_le_mul h3 (le_response T0 (by rwa [abs_of_pos r0])) (sq_nonneg _) (A.nonneg _ _)
  have inj : Function.Injective fun j : ℕ => n + (j + 1) := fun i j h => by simpa using h
  calc ENNReal.ofReal (A.g * T / Real.pi) ≤ ENNReal.ofReal (K * c) := by
        refine ENNReal.ofReal_le_ofReal ?_
        calc A.g * T / Real.pi = x / 2 * c := by simp only [x, c]; field_simp
          _ ≤ K * c := by gcongr
    _ = ∑ _j ∈ Finset.range K, ENNReal.ofReal c := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ENNReal.ofReal_mul K.cast_nonneg, ENNReal.ofReal_natCast]
    _ ≤ ∑ j ∈ Finset.range K, one A (fun ω => ENNReal.ofReal (response ω T)) n (n + (j + 1)) := Finset.sum_le_sum term
    _ ≤ ∑' j : ℕ, one A (fun ω => ENNReal.ofReal (response ω T)) n (n + (j + 1)) := sum_le_tsum _
    _ ≤ _ := tsum_comp_le_tsum_of_injective inj fun m => one A (fun ω => ENNReal.ofReal (response ω T)) n m

/-- The levels above the energy `M` have at least half of the population, if `β` is near enough to `1`. -/
theorem half_beyond (h : 1 < β) {M : ℝ} (hM : 0 ≤ M) (hZ : 1 + M ≤ partition β / 2) :
    ENNReal.ofReal (1 / 2) ≤ ∑' n, if n ∈ states M then 0 else ENNReal.ofReal (share β n) := by
  have Z0 := partition_pos h
  have low : ∑ n ∈ states M, share β n ≤ 1 / 2 := by
    simp only [share]
    rw [← Finset.sum_div, div_le_iff₀ Z0]
    linarith [low_le h hM]
  have split : (1 : ℝ≥0∞) = (∑' n, if n ∈ states M then ENNReal.ofReal (share β n) else 0) +
      ∑' n, if n ∈ states M then 0 else ENNReal.ofReal (share β n) := by
    rw [← tsum_add, ← tsum_share h]
    exact tsum_congr fun n => by split_ifs <;> simp
  have fin : (∑' n, if n ∈ states M then ENNReal.ofReal (share β n) else 0) ≤ ENNReal.ofReal (1 / 2) := by
    rw [tsum_eq_sum (s := states M) fun n hn => ite_eq_right hn, Finset.sum_congr rfl fun n hn => ite_eq_left hn,
      ← ENNReal.ofReal_sum_of_nonneg fun n _ => share_nonneg h n]
    exact ENNReal.ofReal_le_ofReal low
  have two : ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 2) = 1 := by
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
  refine (ENNReal.add_le_add_iff_left (ENNReal.ofReal_ne_top (r := 1 / 2))).1 ?_
  rw [two, split]
  gcongr

/-- **THEOREM** (steady, for a time exponential in the mean energy of the whole). -/
theorem decoherence_linear_long (h : 1 < β) {T : ℝ} (hT : Real.pi ≤ T) (hT' : Real.pi / A.near ≤ T) (hZ : 1 + Real.log (T + 1) ≤ partition β / 2) :
    ENNReal.ofReal (A.g / (2 * Real.pi) * T) ≤ decoherence (noise A β) T := by
  have hπ := Real.pi_pos
  have T0 : 0 < T := hπ.trans_le hT
  have hg := A.g_pos
  have hM : 0 ≤ Real.log (T + 1) := Real.log_nonneg (by linarith)
  rw [decoherence, lintegral_noise]
  calc ENNReal.ofReal (A.g / (2 * Real.pi) * T) = ENNReal.ofReal (1 / 2) * ENNReal.ofReal (A.g * T / Real.pi) := by
        rw [← ENNReal.ofReal_mul (by norm_num)]; congr 1; field_simp
    _ ≤ (∑' n, if n ∈ states (Real.log (T + 1)) then 0 else ENNReal.ofReal (share β n)) * ENNReal.ofReal (A.g * T / Real.pi) := by
        gcongr; exact half_beyond h hM hZ
    _ ≤ _ := by
        rw [← ENNReal.tsum_mul_right]
        refine tsum_le_tsum fun n => ?_
        split_ifs with hn
        · simp
        rcases Nat.eq_zero_or_pos n with rfl | n0
        · simp [share_zero h]
        refine mul_le_mul_right (le_level A hT hT' ?_) _
        rw [mem_states, not_and, not_le] at hn
        have := (Real.log_lt_log_iff (by linarith) (by exact_mod_cast n0)).1 (hn n0)
        linarith

/-- **THEOREM** (steady at its own temperature). At every time, once `β` is near enough to `1`, the decoherence lies between two multiples of the
time that do not depend on `β`. -/
theorem decoherence_linear_own {T : ℝ} (hT : Real.pi ≤ T) (hT' : Real.pi / A.near ≤ T) :
    ∀ᶠ β in 𝓝[>] 1, ENNReal.ofReal (A.g / (2 * Real.pi) * T) ≤ decoherence (noise A β) T ∧
      decoherence (noise A β) T ≤ ENNReal.ofReal (16 * A.G * Real.exp A.far ^ 2 * T) := by
  have hot : ∀ᶠ β : ℝ in 𝓝[>] 1, 1 < β := self_mem_nhdsWithin
  filter_upwards [hot, partition_unbounded.eventually_ge_atTop (2 * (1 + Real.log (T + 1)))] with β h hZ
  exact ⟨decoherence_linear_long A h hT hT' (by linarith), decoherence_le_linear A h (Real.pi_pos.le.trans hT)⟩

/-! ## For ever, or not -/

theorem slow_noise_warm (h : 1 < β) (h' : β ≤ 2) : slow (noise A β) = ∞ := by
  have Z0 := partition_pos h
  have hg := A.g_pos
  let N := ⌈1 / A.near⌉₊ + 1
  let c := A.g / (2 * partition β)
  have hc : 0 < c := by positivity
  have big : ∀ n : ℕ, ENNReal.ofReal (c * (1 / ((n + N : ℕ) : ℝ))) ≤
      ENNReal.ofReal (share β (n + N)) * ∑' m, one A (fun ω => (ENNReal.ofReal (ω ^ 2))⁻¹) (n + N) m := fun n => by
    set j := n + N with hj
    have hj0 : 0 < j := by omega
    have j1 : (1 : ℝ) ≤ j := by exact_mod_cast hj0
    have j0 : (0 : ℝ) < j := by linarith
    have r0 : 0 < rate (j + 1) j := lt_of_lt_of_le (by positivity) (le_rate (k := 1) hj0)
    have r1 := rate_le hj0
    have near : |rate (j + 1) j| ≤ A.near := by
      rw [abs_of_pos r0]
      refine r1.trans ?_
      rw [div_le_iff₀ j0, ← div_le_iff₀' A.near_pos]
      refine (Nat.le_ceil _).trans ?_
      exact_mod_cast (by omega : ⌈1 / A.near⌉₊ ≤ j)
    have low := A.lower (j + 1) j (by omega) hj0 (by omega) near
    have hs : Real.sqrt (((j + 1 : ℕ) : ℝ) * j) ≤ 2 * j := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      push_cast
      nlinarith
    have h3 : A.g / (2 * j) ≤ A.R (j + 1) j := le_trans (by gcongr) low
    have h4 : (j : ℝ) ^ 2 ≤ (rate (j + 1) j ^ 2)⁻¹ := by
      rw [← inv_pow]
      refine pow_le_pow_left₀ j0.le ?_ 2
      rw [le_inv_comm₀ j0 r0, ← one_div]
      exact r1
    have h5 : ((j : ℝ) ^ 2)⁻¹ / partition β ≤ share β j := by
      rw [share, weight, ← Real.rpow_two, ← Real.rpow_neg j0.le]
      gcongr
    refine le_trans ?_ (mul_le_mul_right (le_tsum _ (j + 1)) _)
    rw [one, ite_eq_right (by omega), ← ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_mul (A.nonneg _ _),
      ← ENNReal.ofReal_mul (share_nonneg h _)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc c * (1 / (j : ℝ)) = ((j : ℝ) ^ 2)⁻¹ / partition β * (A.g / (2 * j) * (j : ℝ) ^ 2) := by simp only [c]; field_simp
      _ ≤ _ := mul_le_mul h5 (mul_le_mul h3 h4 (by positivity) (A.nonneg _ _)) (by positivity) (share_nonneg h _)
  have dv : ∑' n : ℕ, ENNReal.ofReal (c * (1 / ((n + N : ℕ) : ℝ))) = ∞ := by
    by_contra hne
    have := ENNReal.summable_toReal hne
    have e : (fun n : ℕ => (ENNReal.ofReal (c * (1 / ((n + N : ℕ) : ℝ)))).toReal) = fun n : ℕ => c * (1 / ((n + N : ℕ) : ℝ)) :=
      funext fun n => ENNReal.toReal_ofReal (by positivity)
    rw [e] at this
    exact Real.not_summable_one_div_natCast ((summable_nat_add_iff N).1 ((summable_mul_left_iff hc.ne').1 this))
  have inj : Function.Injective fun n : ℕ => n + N := fun a b e => by simpa using e
  rw [slow, lintegral_noise, eq_top_iff, ← dv]
  exact (tsum_le_tsum big).trans (tsum_comp_le_tsum_of_injective inj
    fun n => ENNReal.ofReal (share β n) * ∑' m, one A (fun ω => (ENNReal.ofReal (ω ^ 2))⁻¹) n m)

theorem slow_level_le {n : ℕ} (hn : 0 < n) :
    ∑' m, one A (fun ω => (ENNReal.ofReal (ω ^ 2))⁻¹) n m ≤
      ENNReal.ofReal (A.G * Real.exp A.far ^ 3 * n) * (2 * ∑' k : ℕ, ENNReal.ofReal (1 / (k : ℝ) ^ 2)) := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hG : 0 ≤ A.G := by
    have := (A.nonneg 1 1).trans (A.upper 1 1)
    simpa using this
  have term : ∀ m k : ℕ, (m : ℝ) - n = k ∨ (n : ℝ) - m = k → one A (fun ω => (ENNReal.ofReal (ω ^ 2))⁻¹) n m ≤
      ENNReal.ofReal (A.G * Real.exp A.far ^ 3 * n) * ENNReal.ofReal (1 / (k : ℝ) ^ 2) := fun m k hk => by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [one_zero]; exact zero_le
    by_cases e : m = n
    · simp [one, e]
    rw [one, ite_eq_right e]
    by_cases hr : |rate m n| ≤ A.far
    · obtain ⟨h1, h2⟩ := in_reach A hm hn hr
      have habs : |(m : ℝ) - n| = k := by
        rcases hk with hk | hk
        · rw [hk, abs_of_nonneg k.cast_nonneg]
        · rw [abs_sub_comm, hk, abs_of_nonneg k.cast_nonneg]
      have k0 : (0 : ℝ) < k := by
        refine lt_of_le_of_ne k.cast_nonneg fun h0 => e ?_
        rw [← h0, abs_eq_zero, sub_eq_zero] at habs
        exact_mod_cast habs
      rw [habs] at h1
      have q0 : 0 < (k : ℝ) / (n * Real.exp A.far) := by positivity
      have r2 : ((k : ℝ) / (n * Real.exp A.far)) ^ 2 ≤ rate m n ^ 2 := by rw [← sq_abs (rate m n)]; gcongr
      have r3 : 0 < rate m n ^ 2 := lt_of_lt_of_le (by positivity) r2
      rw [← ENNReal.ofReal_inv_of_pos r3, ← ENNReal.ofReal_mul (A.nonneg m n), ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      calc A.R m n * (rate m n ^ 2)⁻¹ ≤ A.G * Real.exp A.far / n * (((k : ℝ) / (n * Real.exp A.far)) ^ 2)⁻¹ := by gcongr
        _ = _ := by field_simp
    · rw [A.beyond m n (not_le.1 hr)]
      simp
  rw [mul_left_comm, ← ENNReal.tsum_mul_left]
  refine around (fun k => term _ k (Or.inl (by push_cast; ring))) fun k => ?_
  rcases le_total k n with h | h
  · exact term _ k (Or.inr (by rw [Nat.cast_sub h]; ring))
  · rw [Nat.sub_eq_zero_of_le h, one_zero]; exact zero_le

theorem slow_noise_cold (h : 2 < β) : slow (noise A β) ≠ ∞ := by
  have h1 : 1 < β := by linarith
  have Z0 := partition_pos h1
  have hG : 0 ≤ A.G := by
    have := (A.nonneg 1 1).trans (A.upper 1 1)
    simpa using this
  have s1 : Summable fun n : ℕ => A.G * Real.exp A.far ^ 3 / partition β * (n : ℝ) ^ (1 - β) :=
    (Real.summable_nat_rpow.2 (by linarith)).mul_left _
  have s2 : Summable fun k : ℕ => 1 / (k : ℝ) ^ 2 := Real.summable_one_div_nat_pow.2 (by norm_num)
  rw [slow, lintegral_noise]
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top s1.tsum_ofReal_ne_top (ENNReal.mul_ne_top (by simp : (2 : ℝ≥0∞) ≠ ∞) s2.tsum_ofReal_ne_top)) ?_
  rw [← ENNReal.tsum_mul_right]
  refine tsum_le_tsum fun n => ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [share_zero h1]
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  refine (mul_le_mul_right (slow_level_le A hn) _).trans (le_of_eq ?_)
  rw [← mul_assoc, ← ENNReal.ofReal_mul (share_nonneg h1 n)]
  congr 2
  rw [share, weight, show (1 : ℝ) - β = -β + 1 by ring, Real.rpow_add n0, Real.rpow_one]
  ring

/-- **THEOREM** (at which temperatures decoherence goes on). -/
theorem unbounded_iff (h : 1 < β) : (∀ B ≠ ∞, ∃ T, B < decoherence (noise A β) T) ↔ β ≤ 2 := by
  constructor
  · intro hB
    by_contra hc
    obtain ⟨B, hB', hb⟩ := bounded_iff.2 (slow_noise_cold A (not_le.1 hc))
    obtain ⟨T, hT⟩ := hB B hB'
    exact absurd (hb T) (not_le.2 hT)
  · intro hb B hB
    by_contra hc
    push Not at hc
    exact bounded_iff.1 ⟨B, hB, hc⟩ (slow_noise_warm A h hb)

/-! ## The assumption can be met -/

/-- The plainest such coupling. -/
def plain : ETH where
  R m n := if |rate m n| ≤ 1 then 1 / Real.sqrt (m * n) else 0
  symm m n := by
    have : |rate m n| = |rate n m| := by rw [← abs_neg]; congr 1; unfold rate; ring
    simp only [this, mul_comm]
  nonneg m n := by split_ifs <;> positivity
  g := 1
  G := 1
  near := 1
  far := 1
  g_pos := one_pos
  near_pos := one_pos
  far_nonneg := zero_le_one
  upper m n := by split_ifs; exacts [le_rfl, by positivity]
  lower m n _ _ _ h := by rw [ite_eq_left h]
  beyond m n h := ite_eq_right (not_le.2 h)

end

end DimensionalUnification.HorizonFriction

#print axioms DimensionalUnification.HorizonFriction.fluctuation_dissipation
#print axioms DimensionalUnification.HorizonFriction.decoherence_le_linear
#print axioms DimensionalUnification.HorizonFriction.decoherence_linear_long
#print axioms DimensionalUnification.HorizonFriction.decoherence_linear_own
#print axioms DimensionalUnification.HorizonFriction.unbounded_iff
#print axioms DimensionalUnification.HorizonFriction.plain
