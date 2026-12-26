import Unification.RegistrationHeat.Saturation

/-!
# An example for the horizon theorems

`balance_iff_einstein`, `einstein_iff_deficit_eq_merged` and
`einstein_of_saturated_mergeFree` rest on many named hypotheses. This file shows that they
can all hold together on one horizon field, with nonzero bits on every null generator. It is a
consistency check. The emitters' windows and the record's labels are chosen to meet the hypotheses,
and nothing here derives them.

* `thermalLedger_reversible`, `singleFamily_elapsed`: a clock that registers once per thermal tick
  `ħ/T`, and what one such emitter loses on a pencil.
* `exists_probDist_entropy`: every entropy `h ≥ 0` is that of some distribution on finitely many
  states.
* `WitnessData.field`, `WitnessData.einstein_direct`: one point, in dimension `d ≥ 3`, with dust
  `T = ρ e₀e₀` and `R = α T`. On one point the divergence and the differential are zero, so
  conservation and the Bianchi identity say nothing.
* `WitnessData.lost`, `WitnessData.crossSection`, `WitnessData.cut`: one emitter per pencil, a
  cross-section, and a record that writes the crossing label itself and merges nothing. The bits are
  `σ δA(k)`.
  `merging_inhabited` in `MergingHorizon.lean` puts these together: every hypothesis holds, and
  Einstein's equation follows.
* `constantCurvature_deltaA_zero`, `constantCurvature_bits_zero`: with `R` a multiple of the metric
  `δA = 0`, so under the balance no pencil loses a bit.
* `covariant_whole_crossings_vanish`: a whole number of emitters whose lost counts scale as `|t|`
  cannot carry the area law. The emitter here scales as `t²` (`WitnessData.lost_bits_smul`).

The same check over whole regions, with the area change read from light rays, is in commit `57e271a3`.
-/

namespace Unification.RegistrationCore

open Landauer Finset

noncomputable section

/-! ## 0. A record that writes the class of what arrives -/

section MergeAppend

variable {R₀ H κ : Type} [Fintype R₀] [DecidableEq R₀] [Fintype H] [DecidableEq H]
  [Fintype κ] [DecidableEq κ]

/-- The joint law of (record, label) at each step of the merging record: at step `0` the record
holds `μ₀` with an empty cell `c₀` and a history with law `ν` arrives; from step `1` on the record
holds `μ₀ × f₊ν` and the arriving label is the blank `h₀`. -/
def mergeJoint (f : H → κ) (μ₀ : ProbDist R₀) (ν : ProbDist H) (c₀ : κ) (h₀ : H) :
    ℕ → ProbDist ((R₀ × κ) × H)
  | 0 => (μ₀.prod (ProbDist.pointMass c₀)).prod ν
  | _ + 1 => (μ₀.prod (pushDist f ν)).prod (ProbDist.pointMass h₀)

/-- The update of the merging record: at step `0` the cell `f x` of the arriving history `x` is
written (the registration; it merges the fibre of `f x`); from step `1` on the record is kept. -/
def mergeAbsorb (f : H → κ) : ℕ → (R₀ × κ) × H → R₀ × κ
  | 0 => fun x => (x.1.1, f x.2)
  | _ + 1 => Prod.fst

omit [DecidableEq H] in
/-- **THEOREM**. Writing the cell of the arriving history gives the record `μ₀ × f₊ν`. -/
theorem push_merge (f : H → κ) (μ₀ : ProbDist R₀) (ν : ProbDist H) (c₀ : κ) :
    pushDist (fun x : (R₀ × κ) × H => (x.1.1, f x.2))
        ((μ₀.prod (ProbDist.pointMass c₀)).prod ν) = μ₀.prod (pushDist f ν) := by
  ext ⟨r, c⟩
  simp only [pushDist_prob, ProbDist.prod, ProbDist.pointMass, Finset.sum_filter,
    Fintype.sum_prod_type, Prod.mk.injEq, ite_and]
  simp only [Finset.mul_sum]
  rw [Finset.sum_eq_single r (fun b _ hb => by simp [hb]) (by simp)]
  rw [Finset.sum_eq_single c₀ (fun b _ hb => by simp [hb]) (by simp)]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hy : f y = c <;> simp [hy]

/-- The record history of the merging record. -/
def mergeHistory (bath : ThermalBath) (f : H → κ) (μ₀ : ProbDist R₀) (ν : ProbDist H) (c₀ : κ)
    (h₀ : H) : CorrRecordHistory bath (R₀ × κ) H where
  joint := mergeJoint f μ₀ ν c₀ h₀
  absorb := mergeAbsorb f
  slot := h₀
  proc k := tightProcess bath (mergeJoint f μ₀ ν c₀ h₀ k)
    ((fstDist (mergeJoint f μ₀ ν c₀ h₀ (k + 1))).prod (ProbDist.pointMass h₀))
  initial_eq _ := rfl
  final_eq _ := rfl
  rec_succ k := by
    cases k with
    | zero =>
      change fstDist ((μ₀.prod (pushDist f ν)).prod (ProbDist.pointMass h₀)) =
        pushDist (fun x : (R₀ × κ) × H => (x.1.1, f x.2))
          ((μ₀.prod (ProbDist.pointMass c₀)).prod ν)
      rw [fstDist_prod, push_merge]
    | succ k =>
      change fstDist ((μ₀.prod (pushDist f ν)).prod (ProbDist.pointMass h₀)) =
        fstDist ((μ₀.prod (pushDist f ν)).prod (ProbDist.pointMass h₀))
      rfl

theorem mergeHistory_record_zero (bath : ThermalBath) (f : H → κ) (μ₀ : ProbDist R₀)
    (ν : ProbDist H) (c₀ : κ) (h₀ : H) :
    (mergeHistory bath f μ₀ ν c₀ h₀).record 0 = μ₀.prod (ProbDist.pointMass c₀) :=
  fstDist_prod _ _

theorem mergeHistory_record_succ (bath : ThermalBath) (f : H → κ) (μ₀ : ProbDist R₀)
    (ν : ProbDist H) (c₀ : κ) (h₀ : H) (k : ℕ) :
    (mergeHistory bath f μ₀ ν c₀ h₀).record (k + 1) = μ₀.prod (pushDist f ν) :=
  fstDist_prod _ _

/-- **The merging record**, with capacity `cap₀` before the registration and `cap₁` after;
`entropy_le` is proved from `H(μ₀) ≤ cap₀` and `H(μ₀) + H(f₊ν) ≤ cap₁`. -/
def mergeRecord (bath : ThermalBath) (f : H → κ) (μ₀ : ProbDist R₀) (ν : ProbDist H) (c₀ : κ)
    (h₀ : H) (cap₀ cap₁ : ℝ) (hc₀ : shannonEntropy μ₀ ≤ cap₀)
    (hc₁ : shannonEntropy μ₀ + shannonEntropy (pushDist f ν) ≤ cap₁) :
    HorizonRecord bath (R₀ × κ) H where
  toCorrRecordHistory := mergeHistory bath f μ₀ ν c₀ h₀
  cap k := if k = 0 then cap₀ else cap₁
  entropy_le k := by
    cases k with
    | zero =>
      change shannonEntropy ((mergeHistory bath f μ₀ ν c₀ h₀).record 0) ≤ _
      rw [mergeHistory_record_zero, shannonEntropy_prod, shannonEntropy_pointMass, add_zero]
      simpa using hc₀
    | succ k =>
      change shannonEntropy ((mergeHistory bath f μ₀ ν c₀ h₀).record (k + 1)) ≤ _
      rw [mergeHistory_record_succ, shannonEntropy_prod]
      simpa using hc₁

section Facts

variable (bath : ThermalBath) (f : H → κ) (μ₀ : ProbDist R₀) (ν : ProbDist H) (c₀ : κ) (h₀ : H)
  (cap₀ cap₁ : ℝ) (hc₀ : shannonEntropy μ₀ ≤ cap₀)
  (hc₁ : shannonEntropy μ₀ + shannonEntropy (pushDist f ν) ≤ cap₁)

theorem mergeRecord_cap_zero : (mergeRecord bath f μ₀ ν c₀ h₀ cap₀ cap₁ hc₀ hc₁).cap 0 = cap₀ :=
  rfl

theorem mergeRecord_cap_one : (mergeRecord bath f μ₀ ν c₀ h₀ cap₀ cap₁ hc₀ hc₁).cap 1 = cap₁ :=
  rfl

theorem mergeRecord_entropy_zero :
    shannonEntropy ((mergeRecord bath f μ₀ ν c₀ h₀ cap₀ cap₁ hc₀ hc₁).record 0) =
      shannonEntropy μ₀ := by
  change shannonEntropy ((mergeHistory bath f μ₀ ν c₀ h₀).record 0) = _
  rw [mergeHistory_record_zero, shannonEntropy_prod, shannonEntropy_pointMass, add_zero]

theorem mergeRecord_entropy_one :
    shannonEntropy ((mergeRecord bath f μ₀ ν c₀ h₀ cap₀ cap₁ hc₀ hc₁).record 1) =
      shannonEntropy μ₀ + shannonEntropy (pushDist f ν) := by
  change shannonEntropy ((mergeHistory bath f μ₀ ν c₀ h₀).record (0 + 1)) = _
  rw [mergeHistory_record_succ, shannonEntropy_prod]

/-- **THEOREM**. The merging record absorbs `H(ν)` over `[0, 1)`: the whole history's
information, since the arriving history is independent of the record. -/
theorem mergeRecord_condInfo :
    (mergeRecord bath f μ₀ ν c₀ h₀ cap₀ cap₁ hc₀ hc₁).condInfo 0 1 = shannonEntropy ν := by
  simp only [CorrRecordHistory.condInfo, Nat.Ico_zero_eq_range, Finset.range_one,
    Finset.sum_singleton]
  exact condEntropy_prod _ _

/-- **THEOREM** (what one registration merges). Over `[0, 1)` the merging record merges exactly
`H(ν) − H(f₊ν)`: the information about the history that its cell does not hold. -/
theorem mergeRecord_mergedInfo :
    (mergeRecord bath f μ₀ ν c₀ h₀ cap₀ cap₁ hc₀ hc₁).mergedInfo 0 1 =
      shannonEntropy ν - shannonEntropy (pushDist f ν) := by
  simp only [HorizonRecord.mergedInfo, Nat.Ico_zero_eq_range, Finset.range_one,
    Finset.sum_singleton, HorizonRecord.merged]
  rw [mergeRecord_entropy_one]
  change shannonEntropy ((μ₀.prod (ProbDist.pointMass c₀)).prod ν) - _ = _
  rw [shannonEntropy_prod, shannonEntropy_prod, shannonEntropy_pointMass]
  ring

/-- **THEOREM**. The merging record merges nothing exactly when `H(f₊ν) = H(ν)`, that is, when
`f` is injective on the histories of positive weight. -/
theorem mergeRecord_mergeFree_iff :
    (mergeRecord bath f μ₀ ν c₀ h₀ cap₀ cap₁ hc₀ hc₁).MergeFree 0 1 ↔
      Set.InjOn f {x | 0 < ν.prob x} := by
  rw [HorizonRecord.mergeFree_iff, mergeRecord_mergedInfo, sub_eq_zero, eq_comm,
    shannonEntropy_push_eq_iff_injOn]

end Facts

end MergeAppend

end

end Unification.RegistrationCore

namespace Unification.RegistrationCore.HorizonPencil

open Real TickCount Horizon Jacobson Matrix Landauer

noncomputable section

/-! ## 1. A thermal emitter -/

/-- The ledger of a clock at temperature `T` with `k_B = 1`, registering once per thermal tick
`ħ / T` of its own proper time: count `τ / (ħ / T)`, heat `T ln 2 ×` count. -/
def thermalLedger {T ħ : ℝ} (hT : 0 < T) (hħ : 0 < ħ) : RegistrationHeat ℝ :=
  RegistrationHeat.ofCount (thermalCount (ħ / (1 * T)) (div_pos hħ (by linarith))) one_pos hT hħ

/-- **THEOREM**. The thermal ledger is reversible: `δQ = T dS` exactly. -/
theorem thermalLedger_reversible {T ħ : ℝ} (hT : 0 < T) (hħ : 0 < ħ) :
    (thermalLedger hT hħ).Reversible :=
  RegistrationHeat.ofCount_reversible _ _ _ _

theorem thermalLedger_thermalTick {T ħ : ℝ} (hT : 0 < T) (hħ : 0 < ħ) :
    (thermalLedger hT hħ).thermalTick = ħ / (1 * T) := rfl

/-- A thermal emitter at temperature `T`, crossing at the reading `cross` of its own clock. -/
def thermalEmitter {T ħ : ℝ} (hT : 0 < T) (hħ : 0 < ħ) (cross : ℝ) : Emitter where
  ledger := thermalLedger hT hħ
  at_thermal_tick _ := rfl
  cross := cross

/-- One emitter crossing a pencil, its clock reading the pencil's label. -/
def singleFamily (E : Emitter) : EmitterFamily Unit where
  emitters := Finset.univ
  emitter _ := E
  clock _ := id
  clock_mono _ := monotone_id

/-- **THEOREM**. One emitter crossing inside `[p, q]` loses `(q − cross) / τ₀` registrations. -/
theorem singleFamily_elapsed (E : Emitter) {p q : ℝ} (hp : p ≤ E.cross) (hq : E.cross ≤ q) :
    (singleFamily E).pencilCount.elapsed p q = (q - E.cross) / E.ledger.thermalTick := by
  rw [EmitterFamily.pencilCount_elapsed]
  simp only [singleFamily, Finset.univ_unique, Finset.sum_singleton]
  exact (singleFamily E).emitter_elapsed_crossing (i := ()) hp hq

/-! ## A distribution with any entropy -/

/-- The mixture `(1 − t) δ₀ + t · uniform` on `Fin (N + 1)`, as a function of `t`. -/
def mixProb (N : ℕ) (t : ℝ) (i : Fin (N + 1)) : ℝ :=
  (1 - t) * (if i = 0 then 1 else 0) + t / (N + 1)

/-- The mixture as a distribution, for `t ∈ [0, 1]`. -/
def mixDist (N : ℕ) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : ProbDist (Fin (N + 1)) where
  prob := mixProb N t
  nonneg i := by
    unfold mixProb
    have : (0 : ℝ) ≤ if i = 0 then 1 else 0 := by split_ifs <;> norm_num
    have : 0 ≤ t / (N + 1) := div_nonneg h0 (by positivity)
    nlinarith
  sum_eq_one := by
    unfold mixProb
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq' Finset.univ (0 : Fin (N + 1))]
    simp only [Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast
    field_simp
    ring

/-- **THEOREM** (every entropy is reached). For every `h ≥ 0` there is a distribution on finitely
many states with Shannon entropy exactly `h` nats. -/
theorem exists_probDist_entropy {h : ℝ} (hh : 0 ≤ h) :
    ∃ N : ℕ, ∃ μ : ProbDist (Fin (N + 1)), shannonEntropy μ = h := by
  set N : ℕ := ⌈Real.exp h⌉₊
  set f : ℝ → ℝ := fun t => ∑ i : Fin (N + 1), Real.negMulLog (mixProb N t i)
  have hcont : Continuous f := by
    refine continuous_finsetSum _ fun i _ => Real.continuous_negMulLog.comp ?_
    unfold mixProb
    fun_prop
  have hf0 : f 0 = 0 := by
    simp only [f, mixProb]
    refine Finset.sum_eq_zero fun i _ => ?_
    split_ifs <;> simp
  have hN : (0 : ℝ) < N + 1 := by positivity
  have hf1 : f 1 = Real.log (N + 1) := by
    simp only [f, mixProb, sub_self, zero_mul, zero_add, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Real.negMulLog]
    push_cast
    rw [one_div, Real.log_inv]
    field_simp
  have hle : h ≤ Real.log (N + 1) := by
    rw [Real.le_log_iff_exp_le hN]
    have := Nat.le_ceil (Real.exp h)
    linarith
  obtain ⟨t, ⟨ht0, ht1⟩, hft⟩ := intermediate_value_Icc zero_le_one hcont.continuousOn
    (show h ∈ Set.Icc (f 0) (f 1) by rw [hf0, hf1]; exact ⟨hh, hle⟩)
  exact ⟨N, mixDist N ht0 ht1, hft⟩

/-! ## 2. The geometry -/

variable {d : ℕ}

/-- Dust at rest in the local frame: `T = ρ e₀ e₀`. -/
def dustT [NeZero d] (ρ : ℝ) : Matrix (Fin d) (Fin d) ℝ := Matrix.diagonal (Pi.single 0 ρ)

theorem dustT_symm [NeZero d] (ρ : ℝ) : (dustT (d := d) ρ).IsSymm := Matrix.isSymm_diagonal _

/-- **THEOREM**. For dust, `k·T k = ρ k₀²`. -/
theorem dust_quad [NeZero d] (ρ : ℝ) (k : Fin d → ℝ) : k ⬝ᵥ (dustT ρ *ᵥ k) = ρ * k 0 ^ 2 := by
  simp only [dustT, Matrix.mulVec_diagonal, dotProduct]
  rw [Finset.sum_eq_single (0 : Fin d)]
  · simp only [Pi.single_eq_same]; ring
  · intro i _ hi; simp [hi]
  · simp

/-- **THEOREM**. A null vector has a nonzero time component. -/
theorem null_time_ne_zero [NeZero d] {k : Fin d → ℝ} (hk : IsNull k) : k 0 ≠ 0 := by
  intro h0
  apply hk.2
  have hf := hk.1
  rw [minkowskiForm_eq, h0] at hf
  simp only [mul_zero, neg_zero, zero_add] at hf
  have hsq : ∀ i ∈ Finset.univ.erase (0 : Fin d), k i * k i = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_self_nonneg (k i)).1 hf
  funext i
  by_cases hi : i = 0
  · subst hi; exact h0
  · exact mul_self_eq_zero.1 (hsq i (Finset.mem_erase.2 ⟨hi, Finset.mem_univ _⟩))

/-- **THEOREM** (constant curvature is not enough). If `R = f G` (de Sitter-like), `δA = 0` on every
null generator. -/
theorem constantCurvature_deltaA_zero (H : HorizonGeometry d) {f : ℝ}
    (hR : H.R = f • minkowskiMatrix d) {k : Fin d → ℝ} (hk : IsNull k) : H.deltaA k = 0 := by
  have h0 : k ⬝ᵥ (minkowskiMatrix d *ᵥ k) = 0 := hk.1
  rw [H.raychaudhuri_area k hk, hR, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, h0]
  ring

/-- **THEOREM**. Under the balance on a constant-curvature geometry, no null pencil loses a bit. -/
theorem constantCurvature_bits_zero {H : HorizonGeometry d} {ι : Type*} (L : LostRegistrars H ι)
    (C : CrossSection H) (hB : RegistrationBalance L C) {f : ℝ}
    (hR : H.R = f • minkowskiMatrix d) {k : Fin d → ℝ} (hk : IsNull k) : L.bits k = 0 := by
  rw [hB k hk, C.gained_eq hk, constantCurvature_deltaA_zero H hR hk, mul_zero]

/-- The data of the witness: dust density `ρ`, registrar density `σ`, `ħ`, boost parameter `κ`,
pencil weight `c` and the cross-section's area `A₀` at the start of each pencil. -/
structure WitnessData where
  ρ : ℝ
  σ : ℝ
  ħ : ℝ
  κ : ℝ
  c : ℝ
  A₀ : ℝ
  ρ_pos : 0 < ρ
  σ_pos : 0 < σ
  ħ_pos : 0 < ħ
  κ_pos : 0 < κ
  c_pos : 0 < c
  A₀_nonneg : 0 ≤ A₀

namespace WitnessData

variable (W : WitnessData)

/-- The coupling `2π / (ħ σ ln 2)`. -/
def α : ℝ := couplingConstant W.ħ (W.σ * Real.log 2)

theorem α_pos : 0 < W.α := by
  have := W.ħ_pos; have := W.σ_pos; have := Real.log_pos one_lt_two; have := Real.pi_pos
  unfold α couplingConstant; positivity

/-- The Unruh temperature `ħ κ / 2π`. -/
def TU : ℝ := W.ħ * W.κ / (2 * Real.pi)

theorem TU_pos : 0 < W.TU := by
  have := W.ħ_pos; have := W.κ_pos; have := Real.pi_pos; unfold TU; positivity

/-- The thermal tick at `T_U` with `k_B = 1`. -/
def τ₀ : ℝ := W.ħ / (1 * W.TU)

theorem τ₀_pos : 0 < W.τ₀ := div_pos W.ħ_pos (by linarith [W.TU_pos])

/-- The Ricci curvature `R = α T`. -/
def ricci [NeZero d] : Matrix (Fin d) (Fin d) ℝ := W.α • dustT W.ρ

/-- The local horizon of the witness. -/
def horizon (d : ℕ) [NeZero d] : HorizonGeometry d where
  T := dustT W.ρ
  R := W.ricci
  T_symm := dustT_symm _
  R_symm := (dustT_symm _).smul _
  η := W.σ * Real.log 2
  η_pos := densityEta_pos W.σ_pos
  ħ := W.ħ
  ħ_pos := W.ħ_pos
  κ := W.κ
  κ_pos := W.κ_pos
  c := W.c
  c_pos := W.c_pos
  deltaQ k := (W.κ * W.c) * (k ⬝ᵥ (dustT W.ρ *ᵥ k))
  deltaA k := W.c * (k ⬝ᵥ (W.ricci *ᵥ k))
  TU := W.TU
  heat_flux _ _ := rfl
  unruh_temp := rfl
  raychaudhuri_area _ _ := rfl

/-- **THEOREM**. `δA(k) = c α ρ k₀²`. -/
theorem horizon_deltaA [NeZero d] (k : Fin d → ℝ) :
    (W.horizon d).deltaA k = W.c * W.α * W.ρ * k 0 ^ 2 := by
  change W.c * (k ⬝ᵥ ((W.α • dustT W.ρ) *ᵥ k)) = _
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, dust_quad]
  ring

theorem horizon_deltaA_nonneg [NeZero d] (k : Fin d → ℝ) : 0 ≤ (W.horizon d).deltaA k := by
  rw [horizon_deltaA]
  have := W.c_pos; have := W.α_pos; have := W.ρ_pos
  positivity

/-- **THEOREM**. `δA > 0` on every null generator: `k·R k = α ρ k₀² > 0` on the whole null cone. -/
theorem horizon_deltaA_pos [NeZero d] {k : Fin d → ℝ} (hk : IsNull k) :
    0 < (W.horizon d).deltaA k := by
  rw [horizon_deltaA]
  have := W.c_pos; have := W.α_pos; have := W.ρ_pos
  have : 0 < k 0 ^ 2 := lt_of_le_of_ne (sq_nonneg _) (pow_ne_zero 2 (null_time_ne_zero hk)).symm
  positivity

/-- The witness region: one point, carrying the horizon of the witness. Its divergence and
differential are the zero maps. -/
def field (d : ℕ) [NeZero d] : SpacetimeHorizonField Unit d where
  T _ := dustT W.ρ
  R _ := W.ricci
  div := 0
  extDeriv := 0
  div_T_eq_zero := rfl
  contracted_bianchi := by simp
  div_scalar_metric _ := rfl
  connected_const f _ := ⟨f (), fun _ => rfl⟩
  η := W.σ * Real.log 2
  η_pos := densityEta_pos W.σ_pos
  ħ := W.ħ
  ħ_pos := W.ħ_pos
  c := W.c
  c_pos := W.c_pos
  horizon _ := W.horizon d
  horizon_T _ := rfl
  horizon_R _ := rfl
  horizon_η _ := rfl
  horizon_ħ _ := rfl
  horizon_c _ := rfl

/-- **THEOREM** (Einstein's equation holds in the witness, directly). With `Λ = ½ tr_G R`,
`R − ½ (tr R) G + Λ G = (2π / ħ σ ln 2) T`. -/
theorem einstein_direct [NeZero d] :
    (W.field d).FieldEquation W.σ :=
  ⟨(1 / 2 : ℝ) * minkowskiTrace (W.ricci (d := d)), fun _ => by
    show W.ricci - ((1 / 2 : ℝ) * minkowskiTrace (W.ricci (d := d))) • minkowskiMatrix d +
      ((1 / 2 : ℝ) * minkowskiTrace (W.ricci (d := d))) • minkowskiMatrix d = W.α • dustT W.ρ
    rw [sub_add_cancel]; rfl⟩

/-! ## 3. The matter count -/

/-- The emitter of every pencil: thermal at `T_U`, `k_B = 1`, crossing at its own reading `0`. -/
def emitter : Emitter := thermalEmitter W.TU_pos W.ħ_pos 0

theorem emitter_thermalTick : W.emitter.ledger.thermalTick = W.τ₀ := rfl

/-- The end of the pencil of `k`: `τ₀ σ δA(k)`. -/
def stopLabel [NeZero d] (k : Fin d → ℝ) : ℝ := W.τ₀ * (W.σ * (W.horizon d).deltaA k)

theorem stopLabel_nonneg [NeZero d] (k : Fin d → ℝ) : 0 ≤ W.stopLabel k :=
  mul_nonneg W.τ₀_pos.le (mul_nonneg W.σ_pos.le (W.horizon_deltaA_nonneg k))

theorem lost_elapsed [NeZero d] (k : Fin d → ℝ) :
    (singleFamily W.emitter).pencilCount.elapsed 0 (W.stopLabel k) =
      W.σ * (W.horizon d).deltaA k := by
  rw [singleFamily_elapsed W.emitter (p := 0) (le_refl _) (W.stopLabel_nonneg k), emitter_thermalTick]
  change (W.stopLabel k - 0) / W.τ₀ = _
  have := W.τ₀_pos.ne'
  unfold stopLabel
  field_simp
  ring

/-- **The witness's matter count.** One whole thermal emitter per null pencil, at `T_U` with
`k_B = 1`, on the interval `[0, τ₀ σ δA(k)]`. The field `flux_is_lost_heat` is proved. -/
def lost (d : ℕ) [NeZero d] : LostRegistrars (W.horizon d) Unit where
  family _ := singleFamily W.emitter
  start _ := 0
  stop k := W.stopLabel k
  start_le k := W.stopLabel_nonneg k
  kB_eq _ _ _ := rfl
  T_eq _ _ _ := rfl
  flux_is_lost_heat k _ := by
    rw [(singleFamily W.emitter).lostHeat_eq (T := W.TU) W.TU_pos W.ħ_pos (fun _ _ => rfl)
      (fun _ _ => rfl) (fun _ _ => thermalLedger_reversible _ _) (W.stopLabel_nonneg k),
      W.lost_elapsed k]
    change (W.κ * W.c) * (k ⬝ᵥ (dustT W.ρ *ᵥ k)) = W.TU * (Real.log 2 * (W.σ * (W.horizon d).deltaA k))
    rw [horizon_deltaA, dust_quad]
    have := W.ħ_pos.ne'; have := W.σ_pos.ne'; have := (Real.log_pos one_lt_two).ne'
    have := Real.pi_pos.ne'
    unfold TU α couplingConstant
    field_simp

/-- **THEOREM**. The witness's emitters are reversible. -/
theorem lost_reversible [NeZero d] : (W.lost d).Reversible :=
  fun _ _ _ => thermalLedger_reversible _ _

/-- **THEOREM**. The witness's bits on the pencil of `k` are `σ δA(k)`. -/
theorem lost_bits [NeZero d] (k : Fin d → ℝ) : (W.lost d).bits k = W.σ * (W.horizon d).deltaA k :=
  W.lost_elapsed k

/-- **THEOREM** (nonzero bits). Every null pencil of the witness loses a positive number of bits. -/
theorem lost_bits_pos [NeZero d] {k : Fin d → ℝ} (hk : IsNull k) : 0 < (W.lost d).bits k := by
  rw [lost_bits]; exact mul_pos W.σ_pos (W.horizon_deltaA_pos hk)

/-! ## 4. The cross-section -/

/-- The witness's cross-section: area `A₀ + s δA(k)` at label `s ∈ [0, 1]`, `σ` registrars per unit
area. Its density and area change are proved. -/
def crossSection (d : ℕ) [NeZero d] : CrossSection (W.horizon d) where
  σ := W.σ
  σ_pos := W.σ_pos
  start _ := 0
  stop _ := 1
  area k s := W.A₀ + s * (W.horizon d).deltaA k
  held k s := W.σ * (W.A₀ + s * (W.horizon d).deltaA k)
  density _ _ := rfl
  area_change _ _ := by ring

/-- **THEOREM** (the balance holds in the witness). -/
theorem balance [NeZero d] : RegistrationBalance (W.lost d) (W.crossSection d) := by
  intro k _
  rw [lost_bits]
  change _ = W.σ * (W.A₀ + 1 * _) - W.σ * (W.A₀ + 0 * _)
  ring

end WitnessData

/-! ## 5. The horizon record: write the label itself, merge nothing -/

/-- The number of states of a distribution with entropy `h` (`exists_probDist_entropy`), less one. -/
def entN {h : ℝ} (hh : 0 ≤ h) : ℕ := (exists_probDist_entropy hh).choose

/-- A distribution with entropy `h` on finitely many states. -/
def entDist {h : ℝ} (hh : 0 ≤ h) : ProbDist (Fin (entN hh + 1)) :=
  (exists_probDist_entropy hh).choose_spec.choose

theorem entDist_entropy {h : ℝ} (hh : 0 ≤ h) : shannonEntropy (entDist hh) = h :=
  (exists_probDist_entropy hh).choose_spec.choose_spec

namespace WitnessData

variable (W : WitnessData)

theorem h₀At_nonneg {s : ℝ} (hs : 0 < s) : 0 ≤ Real.log 2 * (s * W.A₀) :=
  mul_nonneg (Real.log_pos one_lt_two).le (mul_nonneg hs.le W.A₀_nonneg)
abbrev μ₀At {s : ℝ} (hs : 0 < s) : ProbDist (Fin (entN (W.h₀At_nonneg hs) + 1)) := entDist _
abbrev cap₀At (s : ℝ) : ℝ := Real.log 2 * (s * W.A₀)
abbrev cap₁At [NeZero d] (s : ℝ) (k : Fin d → ℝ) : ℝ :=
  Real.log 2 * (s * (W.A₀ + (W.horizon d).deltaA k))
theorem μ₀At_entropy {s : ℝ} (hs : 0 < s) : shannonEntropy (W.μ₀At hs) = W.cap₀At s :=
  entDist_entropy _

theorem h₀_nonneg : 0 ≤ Real.log 2 * (W.σ * W.A₀) := W.h₀At_nonneg W.σ_pos

theorem h₁_nonneg [NeZero d] (k : Fin d → ℝ) : 0 ≤ Real.log 2 * (W.σ * (W.horizon d).deltaA k) :=
  mul_nonneg (Real.log_pos one_lt_two).le (mul_nonneg W.σ_pos.le (W.horizon_deltaA_nonneg k))

/-- The record's bath: `k_B = 1` at `T_U`. -/
def bath : ThermalBath := ⟨1, W.TU, one_pos, W.TU_pos⟩

/-- The record's content at step `0`: entropy `ln 2 σ A₀`. -/
abbrev μ₀ : ProbDist (Fin (entN W.h₀_nonneg + 1)) := W.μ₀At W.σ_pos

/-- The label of the pencil of `k`: entropy `ln 2 σ δA(k)`. -/
def ν [NeZero d] (k : Fin d → ℝ) : ProbDist (Fin (entN (W.h₁_nonneg (d := d) k) + 1)) := entDist _

/-- The capacity at step `0`, `ln 2 σ A₀`. -/
abbrev cap₀ : ℝ := W.cap₀At W.σ

/-- The capacity from step `1` on, `ln 2 σ (A₀ + δA(k))`. -/
abbrev cap₁ [NeZero d] (k : Fin d → ℝ) : ℝ := W.cap₁At W.σ k

theorem μ₀_entropy : shannonEntropy W.μ₀ = W.cap₀ := W.μ₀At_entropy W.σ_pos

theorem ν_entropy [NeZero d] (k : Fin d → ℝ) :
    shannonEntropy (W.ν k) = Real.log 2 * (W.σ * (W.horizon d).deltaA k) := entDist_entropy _

theorem sum_entropy [NeZero d] (k : Fin d → ℝ) :
    shannonEntropy W.μ₀ + shannonEntropy (W.ν k) = W.cap₁ k := by
  rw [μ₀_entropy, ν_entropy]; ring

theorem push_entropy [NeZero d] (k : Fin d → ℝ) :
    shannonEntropy W.μ₀ + shannonEntropy (pushDist id (W.ν k)) = W.cap₁ k := by
  rw [show pushDist id (W.ν k) = W.ν k from pushDist_id' _, W.sum_entropy]

section
variable [NeZero d] (C : CrossSection (W.horizon d)) (hA₀ : ∀ k, C.area k (C.start k) = W.A₀)
  {β κ : (Fin d → ℝ) → Type} [∀ k, Fintype (β k)] [∀ k, DecidableEq (β k)]
  [∀ k, Fintype (κ k)] [∀ k, DecidableEq (κ k)] (f : ∀ k, β k → κ k) (ν : ∀ k, ProbDist (β k))
  (c₀ : ∀ k, κ k) (h₀ : ∀ k, β k)
  (hν : ∀ k, shannonEntropy (ν k) = Real.log 2 * (W.σ * (W.horizon d).deltaA k))
  (hc₁ : ∀ k, shannonEntropy (W.μ₀At C.σ_pos) + shannonEntropy (pushDist (f k) (ν k)) ≤
    W.cap₁At C.σ k)

/-- A horizon cut of `W` for any cross-section `C` starting at area `A₀`. -/
def cutAt : HorizonCut (W.lost d) C where
  pencil k := ⟨Fin (entN (W.h₀At_nonneg C.σ_pos) + 1) × κ k, β k, W.bath,
    mergeRecord W.bath (f k) (W.μ₀At C.σ_pos) (ν k) (c₀ k) (h₀ k) (W.cap₀At C.σ)
      (W.cap₁At C.σ k) (W.μ₀At_entropy C.σ_pos).le (hc₁ k), 0, 1, zero_le_one⟩
  capacity_start k _ := by
    change W.cap₀At C.σ = Real.log 2 * C.held k (C.start k); rw [C.density, hA₀]
  capacity_stop k hk := by
    change W.cap₁At C.σ k = Real.log 2 * C.held k (C.stop k)
    rw [C.density, show C.area k (C.stop k) = W.A₀ + (W.horizon d).deltaA k by
      linarith [C.area_change k hk, hA₀ k]]
  labels_are_lost k _ := by rw [lost_bits]; dsimp; rw [mergeRecord_condInfo, hν]

theorem cutAt_saturatedStart (k : Fin d → ℝ) :
    (W.cutAt C hA₀ f ν c₀ h₀ hν hc₁).SaturatedStart k := by
  dsimp [HorizonCut.SaturatedStart, HorizonRecord.Saturated, cutAt]
  rw [mergeRecord_entropy_zero, W.μ₀At_entropy]; rfl

theorem cutAt_deficitStop (k : Fin d → ℝ) :
    (W.cutAt C hA₀ f ν c₀ h₀ hν hc₁).deficitStop k =
      W.cap₁At C.σ k - (W.cap₀At C.σ + shannonEntropy (pushDist (f k) (ν k))) := by
  dsimp [HorizonCut.deficitStop, HorizonRecord.deficit, cutAt]
  rw [mergeRecord_entropy_one, W.μ₀At_entropy]; rfl
end

/-- **The witness's horizon cut.** The one-bit-per-registrar capacities and the lost-label
identification are proved. -/
def cut [NeZero d] : HorizonCut (W.lost d) (W.crossSection d) :=
  W.cutAt (W.crossSection d) (fun _ => by simp [crossSection]) (fun _ => id) (W.ν (d := d))
    (fun _ => 0) (fun _ => 0) W.ν_entropy fun k => (W.push_entropy k).le

/-- The record of the pencil of `k`: at step `0` it holds `ln 2 σ A₀` nats; the crossing label
carries `ln 2 σ δA(k)` nats and is appended. Capacity `ln 2 σ ×` area at each end. -/
def pencilRecord [NeZero d] (k : Fin d → ℝ) : PencilRecord := (W.cut (d := d)).pencil k

/-- **THEOREM**. The witness's horizon record is saturated at both ends of every null pencil. -/
theorem cut_saturated [NeZero d] : (W.cut (d := d)).HorizonSaturated := fun k _ =>
  ⟨W.cutAt_saturatedStart _ _ _ _ _ _ _ _ k, (HorizonRecord.saturated_iff _ _).2 <|
    (W.cutAt_deficitStop _ _ _ _ _ _ _ _ k).trans <| by
      change W.cap₁ k - (W.cap₀ + _) = 0; rw [← W.μ₀_entropy, W.push_entropy, sub_self]⟩

/-- **THEOREM**. The witness's horizon record merges nothing on any null pencil. -/
theorem cut_mergeFree [NeZero d] : (W.cut (d := d)).HorizonMergeFree := fun k _ =>
  (mergeRecord_mergeFree_iff W.bath id W.μ₀ (W.ν k) 0 0 W.cap₀ (W.cap₁ k) W.μ₀_entropy.le
    (W.push_entropy k).le).2 Function.injective_id.injOn

end WitnessData

/-- The witness data with every constant `1`. -/
def unitData : WitnessData :=
  ⟨1, 1, 1, 1, 1, 1, one_pos, one_pos, one_pos, one_pos, one_pos, zero_le_one⟩

/-! ## Where whole emitters fail: covariance -/

/-- **THEOREM** (obstruction: covariant whole emitters). Suppose the bits lost across every null
pencil are a natural number `N k` of emitters times a per-emitter amount `b k > 0`, and each
emitter's amount is covariant along rays, `b (t k) = |t| b k` (a clock rate per unit label scaling
as `|t|`, as in `continuumBits_smul_rates`). If the area law holds on every null generator, no
emitter crosses any null pencil and `δA = 0` on every null generator. -/
theorem covariant_whole_crossings_vanish (H : HorizonGeometry d) (N : (Fin d → ℝ) → ℕ)
    (b : (Fin d → ℝ) → ℝ) (hb : ∀ k, IsNull k → 0 < b k)
    (hcov : ∀ k, IsNull k → ∀ t : ℝ, t ≠ 0 → b (t • k) = |t| * b k)
    (area : ∀ k, IsNull k → Real.log 2 * ((N k : ℝ) * b k) = H.η * H.deltaA k)
    (k : Fin d → ℝ) (hk : IsNull k) : N k = 0 ∧ H.deltaA k = 0 := by
  have hl := Real.log_pos one_lt_two
  have hN : N k = 0 := by
    set t : ℝ := ((N k : ℝ) + 1)⁻¹
    have ht : 0 < t := by positivity
    obtain ⟨htk, sc⟩ := deltaA_smul H hk ht.ne'
    have e1 := area _ htk
    rw [sc, hcov k hk t ht.ne', abs_of_pos ht] at e1
    have e2 := area k hk
    have hbk := hb k hk
    -- `ln 2 · N(t k) · t · b k = t² · ln 2 · N k · b k`, so `N(t k) = t · N k`.
    have eq : (N (t • k) : ℝ) = t * N k := by
      have : Real.log 2 * b k * t * (N (t • k) : ℝ) = Real.log 2 * b k * t * (t * N k) := by
        have : H.η * (t ^ 2 * H.deltaA k) = t ^ 2 * (H.η * H.deltaA k) := by ring
        rw [this, ← e2] at e1
        linarith
      exact mul_left_cancel₀ (mul_pos (mul_pos hl hbk) ht).ne' this
    have small : (N (t • k) : ℝ) < 1 := by
      rw [eq]
      change ((N k : ℝ) + 1)⁻¹ * N k < 1
      rw [inv_mul_lt_iff₀ (by positivity)]
      linarith
    have zero : N (t • k) = 0 := Nat.lt_one_iff.mp (by exact_mod_cast small)
    rw [zero, Nat.cast_zero] at eq
    exact_mod_cast (mul_eq_zero.mp eq.symm).resolve_left ht.ne'
  refine ⟨hN, ?_⟩
  have := area k hk
  rw [hN, Nat.cast_zero, zero_mul, mul_zero] at this
  exact (mul_eq_zero.mp this.symm).resolve_left H.η_pos.ne'

/-- **THEOREM** (the witness's emitter is not covariant). In the witness the one emitter of the
pencil of `k` loses `σ δA(k)` bits, which scales as `t²` along every null ray, not as `|t|`. -/
theorem WitnessData.lost_bits_smul (W : WitnessData) [NeZero d] {k : Fin d → ℝ} (hk : IsNull k)
    {t : ℝ} (ht : t ≠ 0) : (W.lost d).bits (t • k) = t ^ 2 * (W.lost d).bits k := by
  rw [W.lost_bits, W.lost_bits, (deltaA_smul _ hk ht).2]
  ring

end

end Unification.RegistrationCore.HorizonPencil

#print axioms Unification.RegistrationCore.HorizonPencil.thermalLedger_reversible
#print axioms Unification.RegistrationCore.HorizonPencil.thermalLedger_thermalTick
#print axioms Unification.RegistrationCore.HorizonPencil.singleFamily_elapsed
#print axioms Unification.RegistrationCore.HorizonPencil.exists_probDist_entropy
#print axioms Unification.RegistrationCore.HorizonPencil.dustT_symm
#print axioms Unification.RegistrationCore.HorizonPencil.dust_quad
#print axioms Unification.RegistrationCore.HorizonPencil.null_time_ne_zero
#print axioms Unification.RegistrationCore.HorizonPencil.constantCurvature_deltaA_zero
#print axioms Unification.RegistrationCore.HorizonPencil.constantCurvature_bits_zero
#print axioms Unification.RegistrationCore.HorizonPencil.WitnessData.α_pos
#print axioms Unification.RegistrationCore.HorizonPencil.WitnessData.TU_pos
#print axioms Unification.RegistrationCore.HorizonPencil.WitnessData.τ₀_pos
#print axioms Unification.RegistrationCore.HorizonPencil.WitnessData.horizon_deltaA
#print axioms Unification.RegistrationCore.HorizonPencil.WitnessData.horizon_deltaA_nonneg
#print axioms Unification.RegistrationCore.HorizonPencil.WitnessData.horizon_deltaA_pos
#print axioms Unification.RegistrationCore.HorizonPencil.WitnessData.einstein_direct
#print axioms Unification.RegistrationCore.HorizonPencil.WitnessData.emitter_thermalTick
#print axioms Unification.RegistrationCore.HorizonPencil.WitnessData.stopLabel_nonneg
#print axioms Unification.RegistrationCore.HorizonPencil.WitnessData.lost_elapsed
#print axioms Unification.RegistrationCore.HorizonPencil.WitnessData.lost_reversible
#print axioms Unification.RegistrationCore.HorizonPencil.WitnessData.lost_bits
#print axioms Unification.RegistrationCore.HorizonPencil.WitnessData.lost_bits_pos
#print axioms Unification.RegistrationCore.HorizonPencil.WitnessData.balance
#print axioms Unification.RegistrationCore.HorizonPencil.entDist_entropy
#print axioms Unification.RegistrationCore.HorizonPencil.WitnessData.h₀_nonneg
#print axioms Unification.RegistrationCore.HorizonPencil.WitnessData.h₁_nonneg
#print axioms Unification.RegistrationCore.HorizonPencil.WitnessData.μ₀_entropy
#print axioms Unification.RegistrationCore.HorizonPencil.WitnessData.ν_entropy
#print axioms Unification.RegistrationCore.HorizonPencil.WitnessData.sum_entropy
#print axioms Unification.RegistrationCore.HorizonPencil.WitnessData.cut_saturated
#print axioms Unification.RegistrationCore.HorizonPencil.WitnessData.cut_mergeFree
#print axioms Unification.RegistrationCore.HorizonPencil.covariant_whole_crossings_vanish
#print axioms Unification.RegistrationCore.HorizonPencil.WitnessData.lost_bits_smul
