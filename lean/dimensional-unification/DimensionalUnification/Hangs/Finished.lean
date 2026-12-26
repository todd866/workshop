import DimensionalUnification.Hangs.NonnegativeEnergy

/-!
# What it takes to finish a measurement

The whole has no limit to its dimensions. To measure it completely would put something without limit into one record. This file asks what that would
take, first in samples and then in energy.

**Samples.** Takens (1981) showed that one observable, sampled again and again as a system evolves, can reconstruct the whole system: this is delay
embedding. For a system of `d` dimensions about `2 d + 1` samples are enough. Here the system is the whole, and `d` has no limit. The observable is
`observable a`: the sum of the waves of all the modes, with the coefficient `a p` for the mode `p`.
* `one_observable`: **if no coefficient is zero, one observable along the entire evolution distinguishes every two states.** `left_out`: a mode with
  coefficient zero is never seen. So the observable has to be one that every mode affects.
* `finite_samples_fail`: **no finite number of samples is enough.** However many there are, and wherever they are on the evolution, two different
  states give the same result at all of them.

**Energy.** Energy is never negative, so no record is perfect (`NonnegativeEnergy.not_perfect_record`), though one can come as near as we like
(`NonnegativeEnergy.forward_record`).
* `short_by`: **with a bounded energy, every record falls short by at least a fixed amount.** For each bound `E` there is an `ε > 0`, and no state
  of the forward whole with energy at most `E` has less than the weight `ε` outside a distinguishing set. So to come nearer and nearer takes energy
  without limit, and to finish takes more than there is.

**Taken.** That the observable adds up the waves of the modes: gravity is the candidate, since all energy gravitates, but nothing here is about
gravity. That energy is never negative.

**Not shown.** How `ε` depends on `E`. How long an energy or a number of samples takes on anyone's clock, and so that the universe runs down first.
Whether a smooth horizon, which general relativity lets a falling clock reach, can be distinguished from one that falls short by `ε`. Samples here
are exact numbers: with an exact measurement over a stretch of the evolution the answer may be different.
-/

namespace DimensionalUnification.Finished

open MeasureTheory Function Filter Topology
open DimensionalUnification.Whole DimensionalUnification.WholeRecord DimensionalUnification.WholeCut
open DimensionalUnification.S0 DimensionalUnification.Record DimensionalUnification.Levels DimensionalUnification.NonnegativeEnergy
open scoped ComplexConjugate InnerProductSpace

noncomputable section

/-! ## Samples -/

/-- One observable of the whole: the sum of the waves of all the modes, each with its coefficient. -/
def observable (a : Nat.Primes → ℂ) (θ : State) : ℂ := ∑' p, a p * (θ p).toCircle

variable {a : Nat.Primes → ℂ}

theorem observable_summable (ha : Summable (‖a ·‖)) (θ : State) : Summable fun p => a p * ((θ p).toCircle : ℂ) :=
  .of_norm (by simpa using ha)

theorem observable_continuous (ha : Summable (‖a ·‖)) : Continuous (observable a) :=
  continuous_tsum (fun p => continuous_const.mul (continuous_subtype_val.comp (AddCircle.continuous_toCircle.comp (continuous_apply p)))) ha
    fun p θ => by simp

/-- **THEOREM** (one observable is enough, over the entire evolution). If no coefficient is zero, two states that give the same values all along the
evolution are one state. -/
theorem one_observable (ha : Summable (‖a ·‖)) (h0 : ∀ p, a p ≠ 0) {θ η : State}
    (h : ∀ t, observable a (θ + flow t) = observable a (η + flow t)) : θ = η := by
  classical
  have dense : DenseRange flow := (dense_flow_tail 0).mono (Set.image_subset_range _ _)
  have all : ∀ x, observable a (θ + x) = observable a (η + x) := congrFun <| dense.equalizer
    ((observable_continuous ha).comp (continuous_const_add θ)) ((observable_continuous ha).comp (continuous_const_add η)) (funext h)
  funext p
  let u : State := Pi.single p ((Real.pi : ℝ) : ModePhase)
  have half : ∀ ζ : State, observable a ζ - observable a (ζ + u) = 2 * a p * (ζ p).toCircle := fun ζ => by
    rw [observable, observable, ← (observable_summable ha ζ).tsum_sub (observable_summable ha _), tsum_eq_single p]
    · have : (AddCircle.toCircle ((Real.pi : ℝ) : ModePhase) : ℂ) = -1 := by
        rw [AddCircle.toCircle_apply_mk, div_self Real.two_pi_pos.ne', one_mul, Circle.coe_exp, Complex.exp_pi_mul_I]
      simp only [u, Pi.add_apply, Pi.single_eq_same, AddCircle.toCircle_add, Circle.coe_mul, this]
      ring
    · intro q hq
      simp [u, Pi.single_eq_of_ne hq]
  have e := (half θ).symm.trans ((congrArg₂ (· - ·) (by simpa using all 0) (all u)).trans (half η))
  exact AddCircle.injective_toCircle Real.two_pi_pos.ne' (Subtype.ext (mul_left_cancel₀ (mul_ne_zero two_ne_zero (h0 p)) e))

/-- A mode with coefficient zero is never seen. -/
theorem left_out {p : Nat.Primes} (h0 : a p = 0) {θ η : State} (h : ∀ q ≠ p, θ q = η q) (t : ℝ) :
    observable a (θ + flow t) = observable a (η + flow t) := tsum_congr fun q => by
  by_cases hq : q = p
  · rw [hq, h0, zero_mul, zero_mul]
  · rw [Pi.add_apply, Pi.add_apply, h q hq]

/-- Any number of size at most `2` is the difference of two phases. -/
theorem two_phases {z : ℂ} (hz : ‖z‖ ≤ 2) : ∃ α β : ModePhase, (α.toCircle : ℂ) - β.toCircle = z := by
  let s := Real.arcsin (‖z‖ / 2)
  refine ⟨((z.arg - Real.pi / 2 + s : ℝ) : ModePhase), ((z.arg - Real.pi / 2 - s : ℝ) : ModePhase), ?_⟩
  have hs : Real.sin s = ‖z‖ / 2 := Real.sin_arcsin (by linarith [norm_nonneg z]) (by linarith)
  simp only [AddCircle.toCircle_apply_mk, div_self Real.two_pi_pos.ne', one_mul, Circle.coe_exp]
  have e1 : Complex.exp ((z.arg - Real.pi / 2 : ℝ) * Complex.I) = -Complex.I * Complex.exp (z.arg * Complex.I) := by
    rw [← Complex.exp_neg_pi_div_two_mul_I, ← Complex.exp_add]
    push_cast
    ring_nf
  have e2 : Complex.exp (s * Complex.I) - Complex.exp (-s * Complex.I) = 2 * Complex.I * (‖z‖ / 2 : ℝ) := by
    rw [← hs, Complex.ofReal_sin, Complex.sin]
    linear_combination (Complex.exp (s * Complex.I) - Complex.exp (-s * Complex.I)) * Complex.I_sq
  calc _ = Complex.exp ((z.arg - Real.pi / 2 : ℝ) * Complex.I) * (Complex.exp (s * Complex.I) - Complex.exp (-s * Complex.I)) := by
        rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add]
        push_cast
        ring_nf
    _ = ‖z‖ * Complex.exp (z.arg * Complex.I) := by
        rw [e1, e2]
        push_cast
        linear_combination (-‖z‖ * Complex.exp (z.arg * Complex.I)) * Complex.I_sq
    _ = z := Complex.norm_mul_exp_arg_mul_I z

/-- **THEOREM** (no finite number of samples is enough). For any finite list of values of `t` there are two different states that give the same
result at every one of them. -/
theorem finite_samples_fail (ha : Summable (‖a ·‖)) {k : ℕ} (t : Fin k → ℝ) :
    ∃ θ η : State, θ ≠ η ∧ ∀ j, observable a (θ + flow (t j)) = observable a (η + flow (t j)) := by
  classical
  let e := Infinite.natEmbedding Nat.Primes
  let P : Fin (k + 1) → Nat.Primes := fun i => e i
  have hP : Injective P := fun i j h => Fin.ext (e.injective h)
  let L : (Fin (k + 1) → ℂ) →ₗ[ℂ] Fin k → ℂ := Matrix.mulVecLin (.of fun j i => a (P i) * ((flow (t j) (P i)).toCircle : ℂ))
  obtain ⟨z, hz, hz0⟩ := (Submodule.ne_bot_iff _).1 (LinearMap.ker_ne_bot_of_finrank_lt (f := L) (by simp))
  have hn : 0 < ‖z‖ := norm_pos_iff.2 hz0
  choose α β hαβ using fun i => two_phases (z := (‖z‖ : ℂ)⁻¹ * z i) (by
    rw [norm_mul, norm_inv, Complex.norm_real, norm_norm]
    exact ((inv_mul_le_one₀ hn).2 (norm_le_pi_norm z i)).trans one_le_two)
  refine ⟨extend P α 0, extend P β 0, fun h => hz0 (funext fun i => ?_), fun j => ?_⟩
  · have h1 : α i = β i := by simpa [hP.extend_apply] using congrFun h (P i)
    have h2 := hαβ i
    rw [h1, sub_self] at h2
    simpa [hn.ne'] using h2.symm
  · rw [← sub_eq_zero, observable, observable, ← (observable_summable ha _).tsum_sub (observable_summable ha _),
      tsum_eq_sum (s := Finset.univ.map ⟨P, hP⟩)]
    · rw [Finset.sum_map]
      have h1 : ∑ i, a (P i) * ((flow (t j) (P i)).toCircle : ℂ) * z i = 0 := by
        simpa [L, Matrix.mulVec, dotProduct] using congrFun (LinearMap.mem_ker.1 hz) j
      rw [← mul_zero (‖z‖ : ℂ)⁻¹, ← h1, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Embedding.coeFn_mk, Pi.add_apply, hP.extend_apply, AddCircle.toCircle_add, Circle.coe_mul]
      linear_combination a (P i) * ((flow (t j) (P i)).toCircle : ℂ) * hαβ i
    · intro q hq
      have h1 : ¬ ∃ i, P i = q := by simpa using hq
      simp [extend_apply' _ _ _ h1]

/-! ## Energy -/

/-- The levels as states of the forward whole. -/
def levF (n : ℕ+) : forward := ⟨lev n, Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨n, n.ne_zero, rfl⟩)⟩

theorem levF_orthonormal : Orthonormal ℂ levF := orthonormal_iff_ite.2 fun m n => by
  change coef m (lev n) = _
  rw [coef_lev m.ne_zero n.ne_zero]
  simp

instance : CompleteSpace forward := (Submodule.isClosed_topologicalClosure _).completeSpace_coe

/-- The levels are an orthonormal basis of the forward whole. -/
def axes : HilbertBasis ℕ+ ℂ forward := .mkOfOrthogonalEqBot levF_orthonormal <| (Submodule.eq_bot_iff _).2 fun F hF =>
  Subtype.ext <| eq_zero_of_coef F.2 fun n hn => by
    have h := (Submodule.mem_orthogonal _ _).1 hF (levF ⟨n, Nat.pos_of_ne_zero hn⟩) (Submodule.subset_span (Set.mem_range_self _))
    rwa [Submodule.coe_inner] at h

theorem weights_sum {F : Lp ℂ 2 haar} (hF : F ∈ forward) : HasSum (fun n : ℕ+ => ‖coef n F‖ ^ 2) (‖F‖ ^ 2) := by
  have h := (axes.hasSum_inner_mul_inner ⟨F, hF⟩ ⟨F, hF⟩).mapL Complex.reCLM
  have e : ∀ n : ℕ+, ⟪(axes n : forward), ⟨F, hF⟩⟫_ℂ = coef n F := fun n => by
    rw [axes, HilbertBasis.coe_mkOfOrthogonalEqBot]; rfl
  have g : ∀ c : ℂ, ‖c‖ ^ 2 = (conj c * c).re := fun c => by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  convert h using 1
  · funext n
    rw [← inner_conj_symm, e]
    exact g _
  · rw [Complex.reCLM_apply, inner_self_eq_norm_sq_to_K]
    norm_cast

/-- The mean energy of a state is at most `E`: the level `n` counts with its energy `log n`. -/
def EnergyLe (E : ℝ) (F : Lp ℂ 2 haar) : Prop := ∀ s : Finset ℕ+, ∑ n ∈ s, Real.log n * ‖coef n F‖ ^ 2 ≤ E

/-- The states of the forward whole with energy at most `E`. -/
def bounded (E : ℝ) : Set (Lp ℂ 2 haar) := {F | F ∈ forward ∧ ‖F‖ = 1 ∧ EnergyLe E F}

theorem bounded_closed (E : ℝ) : IsClosed (bounded E) := by
  have h1 : IsClosed {F : Lp ℂ 2 haar | F ∈ forward} := Submodule.isClosed_topologicalClosure _
  have h2 : IsClosed {F : Lp ℂ 2 haar | ‖F‖ = 1} := isClosed_eq continuous_norm continuous_const
  have h3 : IsClosed {F : Lp ℂ 2 haar | EnergyLe E F} := by
    simp only [EnergyLe, Set.ofPred_forall]
    exact isClosed_iInter fun s => isClosed_le (continuous_finsetSum _ fun n _ => continuous_const.mul
      ((coef n).continuous.norm.pow 2)) continuous_const
  exact h1.inter (h2.inter h3)

/-- A state truncated to its first `N` levels. -/
def truncation (N : ℕ) (F : Lp ℂ 2 haar) : Lp ℂ 2 haar := ∑ n ∈ Finset.Icc 1 N, coef n F • lev n

theorem coef_truncation (N : ℕ) (F : Lp ℂ 2 haar) {m : ℕ} (hm : m ≠ 0) : coef m (truncation N F) = if m ≤ N then coef m F else 0 := by
  rw [truncation, map_sum, Finset.sum_congr rfl fun n hn => by
    rw [map_smul, coef_lev hm (Nat.pos_iff_ne_zero.1 (Finset.mem_Icc.1 hn).1), smul_eq_mul, mul_ite, mul_one, mul_zero]]
  simp [Finset.sum_ite_eq, Nat.one_le_iff_ne_zero, hm]

theorem truncation_near {E : ℝ} {F : Lp ℂ 2 haar} (hF : F ∈ bounded E) {N : ℕ} (hN : 1 ≤ N) :
    ‖F - truncation N F‖ ^ 2 ≤ E / Real.log (N + 1) := by
  have hlog : 0 < Real.log (N + 1) := Real.log_pos (by exact_mod_cast Nat.lt_succ_of_le hN)
  have mem : F - truncation N F ∈ forward := forward.sub_mem hF.1 <| forward.sum_mem fun n hn => forward.smul_mem _
    (levF ⟨n, (Finset.mem_Icc.1 hn).1⟩).2
  refine hasSum_le_of_sum_le (weights_sum mem) fun s => ?_
  rw [le_div_iff₀ hlog, Finset.sum_mul]
  refine (Finset.sum_le_sum fun n _ => ?_).trans (hF.2.2 s)
  rw [map_sub, coef_truncation N F n.ne_zero]
  split_ifs with h
  · rw [sub_self, norm_zero]
    have := Real.log_nonneg (show (1 : ℝ) ≤ (n : ℕ) by exact_mod_cast n.pos)
    simpa using mul_nonneg this (sq_nonneg _)
  · rw [sub_zero, mul_comm]
    refine mul_le_mul_of_nonneg_right (Real.log_le_log (by positivity) ?_) (sq_nonneg _)
    exact_mod_cast Nat.lt_of_not_le h

/-- **With bounded energy there is only so much room:** the states of energy at most `E` are compact. -/
theorem bounded_compact (E : ℝ) : IsCompact (bounded E) := by
  refine isCompact_iff_totallyBounded_isComplete.2 ⟨Metric.totallyBounded_iff.2 fun ε hε => ?_, (bounded_closed E).isComplete⟩
  obtain ⟨N, hN1, hN⟩ : ∃ N : ℕ, 1 ≤ N ∧ E / Real.log (N + 1) < (ε / 2) ^ 2 := by
    have h : Tendsto (fun N : ℕ => E / Real.log (N + 1)) atTop (𝓝 0) := (Real.tendsto_log_atTop.comp
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)).const_div_atTop E
    exact ((eventually_ge_atTop 1).and (h.eventually_lt_const (by positivity))).exists
  let f : (ℕ → ℂ) → Lp ℂ 2 haar := fun c => ∑ n ∈ Finset.Icc 1 N, c n • lev n
  have hf : Continuous f := continuous_finsetSum _ fun n _ => (continuous_apply n).smul continuous_const
  have K : IsCompact (f '' Set.pi Set.univ fun n => Metric.closedBall 0 ‖lev n‖) :=
    (isCompact_univ_pi fun n => isCompact_closedBall _ _).image hf
  obtain ⟨t, ht, hcover⟩ := Metric.totallyBounded_iff.1 K.totallyBounded (ε / 2) (half_pos hε)
  refine ⟨t, ht, fun F hF => ?_⟩
  have h1 : truncation N F ∈ f '' Set.pi Set.univ fun n => Metric.closedBall 0 ‖lev n‖ := ⟨fun n => coef n F, fun n _ => by
    rw [mem_closedBall_zero_iff]
    have h := norm_inner_le_norm (𝕜 := ℂ) (lev n) F
    rw [hF.2.1, mul_one] at h
    exact h, rfl⟩
  obtain ⟨y, hy, hd⟩ := Set.mem_iUnion₂.1 (hcover h1)
  refine Set.mem_iUnion₂.2 ⟨y, hy, ?_⟩
  have h2 : dist F (truncation N F) < ε / 2 := by
    rw [dist_eq_norm]
    exact lt_of_pow_lt_pow_left₀ 2 (half_pos hε).le ((truncation_near hF hN1).trans_lt hN)
  exact (dist_triangle F (truncation N F) y).trans_lt (by linarith [Metric.mem_ball.1 hd])

/-- The part of a state outside `W`. -/
def outside (W : Set State) : Lp ℂ 2 haar →L[ℂ] Lp ℂ 2 (haar.restrict Wᶜ) := LpToLpRestrictCLM State ℂ ℂ haar 2 Wᶜ

theorem miss_eq (W : Set State) {ψ : State → ℂ} (h : MemLp ψ 2 haar) : miss W ψ = ‖outside W h.toLp‖ ^ 2 := by
  have e : ⟪outside W h.toLp, outside W h.toLp⟫_ℂ = (miss W ψ : ℂ) := by
    rw [L2.inner_def, miss, ← integral_complex_ofReal]
    refine integral_congr_ae ?_
    filter_upwards [LpToLpRestrictCLM_coeFn ℂ Wᶜ h.toLp, ae_restrict_of_ae h.coeFn_toLp] with θ h1 h2
    rw [outside, h1, h2, RCLike.inner_apply, Complex.mul_conj]
  rw [inner_self_eq_norm_sq_to_K] at e
  exact Complex.ofReal_injective (by rw [← e]; push_cast; rfl)

variable {d N : ℕ} [NeZero N] {p : Fin d → Nat.Primes}

/-- **THEOREM** (short by a fixed amount). For each bound `E` on the energy there is an `ε > 0`: every state of the forward whole with energy at
most `E` has at least the weight `ε` outside the distinguishing set. So no bounded energy finishes a record, or comes nearer than `ε` to it. -/
theorem short_by (hN : 2 ≤ N) (hd : 0 < d) {W : Set State} (mW : MeasurableSet W) (tells : Distinguishes N p W) (E : ℝ) :
    ∃ ε > 0, ∀ ψ : State → ℂ, ∀ h : MemLp ψ 2 haar, h.toLp ∈ bounded E → ε ≤ miss W ψ := by
  by_cases hne : (bounded E).Nonempty
  · obtain ⟨F, hF, hmin⟩ := (bounded_compact E).exists_isMinOn hne ((outside W).continuous.norm.pow 2).continuousOn
    refine ⟨_, ?_, fun ψ h hψ => (hmin hψ).trans_eq (miss_eq W h).symm⟩
    refine (sq_nonneg _).lt_of_ne' fun h0 => ?_
    have h1 : outside W F = 0 := norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h0)
    have h2 : ∀ᵐ θ ∂haar, θ ∈ Wᶜ → F θ = 0 := by
      rw [← ae_restrict_iff' mW.compl]
      filter_upwards [LpToLpRestrictCLM_coeFn ℂ Wᶜ F, (Lp.eq_zero_iff_ae_eq_zero.1 h1)] with θ a b
      rw [← a]
      exact b
    have h3 : W.indicator F =ᵐ[haar] F := by
      filter_upwards [h2] with θ hθ
      by_cases hW : θ ∈ W
      · rw [Set.indicator_of_mem hW]
      · rw [Set.indicator_of_notMem hW, hθ hW]
    have m := (Lp.memLp F).indicator mW.nullMeasurableSet
    have e : m.toLp = F := (MemLp.toLp_congr m (Lp.memLp F) h3).trans (Lp.toLp_coeFn F _)
    have z := not_perfect_record hN hd tells m (by rw [e]; exact hF.1) fun θ h => by
      by_contra hW
      exact h (Set.indicator_of_notMem hW _)
    have : F = 0 := Lp.eq_zero_iff_ae_eq_zero.2 (h3.symm.trans z)
    simpa [this] using hF.2.1
  · exact ⟨1, one_pos, fun ψ h hψ => absurd ⟨_, hψ⟩ hne⟩

end

end DimensionalUnification.Finished

#print axioms DimensionalUnification.Finished.one_observable
#print axioms DimensionalUnification.Finished.finite_samples_fail
#print axioms DimensionalUnification.Finished.short_by
