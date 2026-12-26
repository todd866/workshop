import Unification.RegistrationHeat.Witness
import Unification.RegistrationHeat.WholeRecord

/-!
# The merging record on the horizon

`MergingRecord` proves that the programme's own record of an unclocked whole merges: a
registration writes the cell of a class of histories, not the history, and what the cell does not
separate stays in the reversible whole. `Saturation.lean` proves that Einstein's equation, under
its named hypotheses, holds exactly when each horizon record's end deficit equals the information
it merged (`einstein_iff_deficit_eq_merged`). This module puts the merging record on the horizon
and computes both sides.

**§1 The merging record** (`mergeRecord`, in `Witness.lean`). A `HorizonRecord` that, at its one registration, writes
the cell `f x` of the arriving history `x` (law `ν`). THEOREMS: it absorbs `H(ν)`
(`mergeRecord_condInfo`), merges exactly `H(ν) − H(f₊ν)` (`mergeRecord_mergedInfo`), and merges
nothing exactly when `f` is injective on the histories of positive weight
(`mergeRecord_mergeFree_iff`).

**§2 The general partition statement.** For equally weighted histories (`uniformHist`):
`H(f₊ν) = ln |H| − (1/|H|) Σ_c |fibre c| ln |fibre c|` (`shannonEntropy_push_uniformHist`); the
merged information is the mean log class size (`merged_uniformHist`), at least
`ln 2 · unregisteredBits f` (`merged_uniformHist_ge`), and exactly `ln T` with `ln r` kept for
uniform classes of size `T` over `r` cells (`push_uniformHist_uniform`).

**§3 The stored fraction.** `HorizonRecord.MergesFraction θ` (merged `= (1 − θ) ×` absorbed). It is
a THEOREM for uniform classes with `θ = ln r / ln (r T)` (`mergeRecord_fraction_uniform`); at the
power law of `MergingRecord.cellsAt`, `θ = w / 3` exactly for every `N > 1` (`fraction_power`),
`3/4` at `w = 9/4` (`fraction_nine_fourths`); counted in one-bit registrations of one-bit histories
it is `a / (a + b)` (`storedFraction_pow_two`, i.e. `R(n)/n³`); for the library's `R(n)` the fraction
`ln R(n) / ln n³` tends to `3/4` and is at least `3/4` for `n ≥ 2` (`rankFraction_tendsto`,
`rankFraction_ge`).

**§4 On the horizon.** `HorizonCut.MergingLaw θ`, a **NAMED HYPOTHESIS**: on every null pencil the
record merges the fraction `1 − θ k` of what it absorbs. THEOREMS, with no saturation:
the record keeps `θ ln 2 · bits` and merges `(1 − θ) ln 2 · bits` (`entropyGain_eq`, `merged_eq`);
with the heat law these are `θ δQ/T_U` and `(1 − θ) δQ/T_U` (`split_clausius`); the merged part is
paid, at least `(1 − θ) δQ` when the record's bath is at `T_U` (`heat_ge_flux`).
* Branch S (saturated at both ends): the cross-section gains `θ · bits` (`gained_of_saturated`); the
  balance fails by exactly `(1 − θ) · bits` (`bits_sub_gained`, `balance_fails_of_saturated`); with
  one `θ > 0` it holds at the density `σ/θ` (`balance_rescaled`), so by `balance_iff_einstein`
  Einstein's equation holds with `G_N = θ/(4ħσ ln 2)` (`newtonG_merging`) and fails at `σ` for
  `θ ≠ 1`; a `θ` that differs between two null directions admits no coupling at all
  (`no_balance_of_varying`).
* Branch D (saturated at the start only): Einstein's equation at the density `σ` holds exactly when
  every record ends short of its capacity by `(1 − θ) ln 2 · bits` (`balance_at_iff_deficit`).
* Obstructions on the whole null cone: a record absorbing `ln` of a natural number on every null
  pencil (uniform labels) forces zero bits (`bits_eq_zero_of_log_nat`); a power law
  `bits = b · gained^α`, `α ≠ 1`, or a logarithmic law `bits = b ln gained`, forces `δA = 0`
  (`power_law_vanish`, `log_law_vanish`). Exponents: `N^{9/4} = (N²)^{9/8}`
  (`nine_fourths_of_area`), `R^{4/3}` histories for `R` registrations (`histories_of_registrations`),
  and no exponent `≠ 1` and no logarithm is an area law (`not_area_law_of_exponent`,
  `not_area_law_of_log`).

**§5 Saturation from the finite cut.** A finite cut's record (capacity `ln` of its count of
states) is saturated exactly when it is uniform over its states (`shannonEntropy_eq_log_card_iff`,
`HorizonRecord.ofStates_saturated_iff`); the merging record is saturated after its registration
exactly when its cells are equally likely (`mergeRecord_saturated_one_iff`), which equally
weighted histories with uniform classes give (`mergeRecord_saturated_of_uniform`), and which
unequal classes do not (`unequal_classes_unsaturated`, a counterexample).

**§6 Witness.** Both branches are inhabited on the whole null cone with positive bits, every named
field proved, for every `θ` in range (`merging_inhabited`). The laws there are chosen to meet the hypotheses: a
consistency proof, not a derivation.

What the merged part is: information removed from the record, exported as heat to the record's
bath; the whole keeps it (`TimeFromReversibleWhole.erased_goes_to_whole`). Nothing here models
where the bath is.
-/

namespace Unification.RegistrationCore

open Landauer Finset Filter
open scoped Topology

noncomputable section

/-! ## 2. The general partition statement: what a readout of equally weighted histories merges -/

section Partition

open MergingRecord

variable {H κ : Type} [Fintype H] [DecidableEq H] [Fintype κ] [DecidableEq κ] [Nonempty H]

/-- Equally weighted histories. -/
def uniformHist (H : Type) [Fintype H] [DecidableEq H] [Nonempty H] : ProbDist H :=
  ProbDist.uniformOn Finset.univ Finset.univ_nonempty

theorem uniformHist_entropy : shannonEntropy (uniformHist H) = Real.log (Fintype.card H : ℝ) := by
  rw [uniformHist, shannonEntropy_uniformOn, Finset.card_univ]

/-- **THEOREM**. Under equally weighted histories the cell `c` has weight `|fibre c| / |H|`. -/
theorem push_uniformHist_prob (f : H → κ) (c : κ) :
    (pushDist f (uniformHist H)).prob c =
      ((fibre f c).card : ℝ) * (Fintype.card H : ℝ)⁻¹ := by
  rw [uniformHist, pushDist_uniformOn_prob, Finset.card_univ]
  rfl

theorem negMulLog_mul_inv {a N : ℝ} (ha : 0 ≤ a) (hN : 0 < N) :
    Real.negMulLog (a * N⁻¹) = a * N⁻¹ * (Real.log N - Real.log a) := by
  rcases ha.eq_or_lt with h0 | hpos
  · rw [← h0]; simp
  · rw [Real.negMulLog, Real.log_mul hpos.ne' (inv_ne_zero hN.ne'), Real.log_inv]
    ring

/-- **THEOREM** (the cells' entropy, exact). With equally weighted histories,
`H(f₊ν) = ln |H| − (1/|H|) Σ_c |fibre c| ln |fibre c|`. -/
theorem shannonEntropy_push_uniformHist (f : H → κ) :
    shannonEntropy (pushDist f (uniformHist H)) =
      Real.log (Fintype.card H : ℝ) -
        (Fintype.card H : ℝ)⁻¹ * ∑ c, ((fibre f c).card : ℝ) * Real.log ((fibre f c).card : ℝ) := by
  have hN : (0 : ℝ) < Fintype.card H := by exact_mod_cast Fintype.card_pos
  unfold shannonEntropy
  simp_rw [push_uniformHist_prob, negMulLog_mul_inv (Nat.cast_nonneg _) hN]
  have hsum : ∑ c, ((fibre f c).card : ℝ) = Fintype.card H := by exact_mod_cast sum_fibre_card f
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  rw [← Finset.sum_mul, ← Finset.sum_mul, hsum, Finset.mul_sum]
  field_simp

/-- **THEOREM** (what is merged, exact: the general partition statement). A registration of an
equally weighted history into the cell of its class merges `(1/|H|) Σ_c |fibre c| ln |fibre c|`
nats: the mean, over histories, of the logarithm of the size of the class it is merged into. -/
theorem merged_uniformHist (f : H → κ) :
    shannonEntropy (uniformHist H) - shannonEntropy (pushDist f (uniformHist H)) =
      (Fintype.card H : ℝ)⁻¹ * ∑ c, ((fibre f c).card : ℝ) * Real.log ((fibre f c).card : ℝ) := by
  rw [uniformHist_entropy, shannonEntropy_push_uniformHist]; ring

/-- **THEOREM**. Under equally weighted histories the cells hold at most `ln (registrations)`. -/
theorem push_uniformHist_le (f : H → κ) :
    shannonEntropy (pushDist f (uniformHist H)) ≤ Real.log (registrations f : ℝ) := by
  refine shannonEntropy_le_log_card_of_support _ (written f) (Finset.univ_nonempty.image f) ?_
  intro c hc
  rw [push_uniformHist_prob, fibre_eq_empty_of_not_mem hc, Finset.card_empty, Nat.cast_zero,
    zero_mul]

/-- **THEOREM**. The registration of an equally weighted history merges at least
`ln 2 · unregisteredBits f` nats. -/
theorem merged_uniformHist_ge (f : H → κ) :
    Real.log 2 * unregisteredBits f ≤
      shannonEntropy (uniformHist H) - shannonEntropy (pushDist f (uniformHist H)) := by
  have h := push_uniformHist_le f
  have hN : (0 : ℝ) < Fintype.card H := by exact_mod_cast Fintype.card_pos
  have hr : (0 : ℝ) < registrations f := by exact_mod_cast registrations_pos f
  rw [uniformHist_entropy, unregisteredBits, Real.logb, Real.logb, ← sub_div,
    mul_div_cancel₀ _ (Real.log_pos one_lt_two).ne']
  linarith

/-- **THEOREM** (uniform classes). If every written cell merges `T` histories, the cells hold
exactly `ln r` nats (`r` the registrations) and the registration merges exactly `ln T`. -/
theorem push_uniformHist_uniform {f : H → κ} {T : ℕ}
    (hT : ∀ c ∈ written f, (fibre f c).card = T) :
    shannonEntropy (pushDist f (uniformHist H)) = Real.log (registrations f : ℝ) ∧
      shannonEntropy (uniformHist H) - shannonEntropy (pushDist f (uniformHist H)) =
        Real.log (T : ℝ) := by
  have hcard := card_eq_registrations_mul hT
  have hN : (0 : ℝ) < Fintype.card H := by exact_mod_cast Fintype.card_pos
  have hr : (0 : ℝ) < registrations f := by exact_mod_cast registrations_pos f
  have hTpos : (0 : ℝ) < T := by
    have : (Fintype.card H : ℝ) = registrations f * T := by exact_mod_cast hcard
    rw [this] at hN
    exact pos_of_mul_pos_right hN hr.le
  have hsum : ∑ c, ((fibre f c).card : ℝ) * Real.log ((fibre f c).card : ℝ) =
      (registrations f : ℝ) * (T * Real.log T) := by
    rw [← Finset.sum_subset (Finset.subset_univ (written f)) (fun c _ hc => by
      rw [fibre_eq_empty_of_not_mem hc]; simp)]
    rw [Finset.sum_congr rfl (fun c hc => by rw [hT c hc]), Finset.sum_const, nsmul_eq_mul]
    rfl
  have hm := merged_uniformHist f
  rw [hsum] at hm
  have hNe : (Fintype.card H : ℝ) = registrations f * T := by exact_mod_cast hcard
  rw [hNe] at hm
  have hm' : shannonEntropy (uniformHist H) - shannonEntropy (pushDist f (uniformHist H)) =
      Real.log T := by
    rw [hm]; field_simp
  refine ⟨?_, hm'⟩
  have he := uniformHist_entropy (H := H)
  rw [hNe, Real.log_mul hr.ne' hTpos.ne'] at he
  linarith

end Partition

/-! ## 3. The stored fraction -/

section Fraction

variable {bath : ThermalBath} {R β : Type*} [Fintype R] [DecidableEq R] [Fintype β]
  [DecidableEq β]

/-- **NAMED HYPOTHESIS** form (a merging law with stored fraction `θ`): over `[p, q)` the record
merges the fraction `1 − θ` of the information it absorbs, and so keeps the fraction `θ`. It is a
theorem for the merging record with uniform classes (`mergeRecord_fraction_uniform`). -/
def HorizonRecord.MergesFraction (Hr : HorizonRecord bath R β) (θ : ℝ) (p q : ℕ) : Prop :=
  Hr.mergedInfo p q = (1 - θ) * Hr.condInfo p q

/-- **THEOREM**. A record that merges the fraction `1 − θ` of what it absorbs gains `θ` times the
information absorbed. -/
theorem HorizonRecord.entropy_gain_of_fraction (Hr : HorizonRecord bath R β) {θ : ℝ} {p q : ℕ}
    (hpq : p ≤ q) (h : Hr.MergesFraction θ p q) :
    shannonEntropy (Hr.record q) - shannonEntropy (Hr.record p) = θ * Hr.condInfo p q := by
  rw [Hr.entropy_gain_eq hpq, h]; ring

/-- The stored fraction of a registration of uniform classes: `ln r / ln (r T)`, with `r` cells
written and `T` histories per class. -/
def storedFraction (r T : ℕ) : ℝ := Real.log (r : ℝ) / Real.log ((r : ℝ) * T)

open MergingRecord in
/-- **THEOREM** (the merging law, exact, for uniform classes). The merging record of equally
weighted histories into cells that each merge `T` of them keeps the fraction
`ln r / ln (r T)` of what it absorbs and merges the rest: `mergedInfo = ln T`,
`condInfo = ln (r T)`. -/
theorem mergeRecord_fraction_uniform {R₀ H κ : Type} [Fintype R₀] [DecidableEq R₀] [Fintype H]
    [DecidableEq H] [Fintype κ] [DecidableEq κ] [Nonempty H] {f : H → κ} {T : ℕ}
    (hT : ∀ c ∈ written f, (fibre f c).card = T) (μ₀ : ProbDist R₀) (c₀ : κ) (h₀ : H)
    (cap₀ cap₁ : ℝ) (hc₀ : shannonEntropy μ₀ ≤ cap₀)
    (hc₁ : shannonEntropy μ₀ + shannonEntropy (pushDist f (uniformHist H)) ≤ cap₁) :
    (mergeRecord bath f μ₀ (uniformHist H) c₀ h₀ cap₀ cap₁ hc₀ hc₁).MergesFraction
      (storedFraction (registrations f) T) 0 1 := by
  obtain ⟨-, hm⟩ := push_uniformHist_uniform hT
  have hcard := card_eq_registrations_mul hT
  unfold HorizonRecord.MergesFraction storedFraction
  rw [mergeRecord_mergedInfo, mergeRecord_condInfo, hm, uniformHist_entropy]
  have hNe : (Fintype.card H : ℝ) = registrations f * T := by exact_mod_cast hcard
  rw [hNe]
  have hr : (0 : ℝ) < registrations f := by exact_mod_cast registrations_pos f
  have hN : (0 : ℝ) < Fintype.card H := by exact_mod_cast Fintype.card_pos
  have hTpos : (0 : ℝ) < T := by
    rw [hNe] at hN; exact pos_of_mul_pos_right hN hr.le
  rw [Real.log_mul hr.ne' hTpos.ne']
  by_cases h0 : Real.log (registrations f : ℝ) + Real.log T = 0
  · have h1 := Real.log_nonneg (show (1 : ℝ) ≤ registrations f by exact_mod_cast registrations_pos f)
    have h2 := Real.log_nonneg (show (1 : ℝ) ≤ T by
      exact_mod_cast Nat.one_le_iff_ne_zero.2 (by rintro rfl; simp at hTpos))
    have hT0 : Real.log (T : ℝ) = 0 := by linarith
    rw [h0, hT0]; ring
  · field_simp; ring

/-- **THEOREM** (the merging law at a power law). With `N^w` cells of `N^{3−w}` histories each
(`MergingRecord.cellsAt`, `classAt`), `N > 1`, the stored fraction is exactly `w / 3`, for every
`N`. -/
theorem fraction_power {N : ℝ} (hN : 1 < N) (w : ℝ) :
    Real.log (MergingRecord.cellsAt N w) /
        Real.log (MergingRecord.cellsAt N w * MergingRecord.classAt N w) = w / 3 := by
  have hN0 : 0 < N := by linarith
  rw [MergingRecord.cellsAt_mul_classAt hN0, MergingRecord.cellsAt, Real.log_rpow hN0,
    Real.log_rpow hN0]
  have hl := (Real.log_pos hN).ne'
  field_simp

/-- **THEOREM**. At the programme's exponent `w = 9/4` the stored fraction is `3/4` and the merged
fraction `1/4`. -/
theorem fraction_nine_fourths {N : ℝ} (hN : 1 < N) :
    Real.log (MergingRecord.cellsAt N (9 / 4)) /
        Real.log (MergingRecord.cellsAt N (9 / 4) * MergingRecord.classAt N (9 / 4)) = 3 / 4 := by
  rw [fraction_power hN]; norm_num

/-- **THEOREM** (count accounting). A readout of `a + b` fair bits that keeps `a` of them
(`2^a` cells of `2^b` histories each) stores the fraction `a / (a + b)`. With `a = R(n)`
registrations of one bit each and `a + b = n³` histories of one bit each, the fraction is
`R(n) / n³`. -/
theorem storedFraction_pow_two (a b : ℕ) (hab : 0 < a + b) :
    storedFraction (2 ^ a) (2 ^ b) = (a : ℝ) / (a + b) := by
  unfold storedFraction
  push_cast
  rw [← pow_add, Real.log_pow, Real.log_pow]
  have hl := (Real.log_pos one_lt_two).ne'
  have : ((a + b : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hab.ne'
  push_cast at this ⊢
  field_simp

open TimeFromCancellation in
/-- **THEOREM** (finite `n`). The stored fraction of a uniform-class record with `R(n)` cells
(`R(n) = Whole.separatedRank ℝ n`, the fewest terms of a whole over `ℝ`) of the `n³` histories,
`ln R(n) / ln n³`, tends to `3/4`. Its value at a finite `n` is not determined here beyond the
bound `rankFraction_ge`. -/
theorem rankFraction_tendsto :
    Tendsto (fun n : ℕ => Real.log (Whole.separatedRank ℝ n : ℝ) / Real.log ((n : ℝ) ^ 3))
      atTop (𝓝 (3 / 4)) := by
  have h := log_bestTicks_div_log_tendsto
  have hlim : Tendsto (fun n : ℕ => 1 - (1 / 3) * (Real.log (bestTicks ℝ n) / Real.log (n : ℝ)))
      atTop (𝓝 (3 / 4)) := by
    have := (tendsto_const_nhds (x := (1 : ℝ))).sub (h.const_mul (1 / 3))
    convert this using 2; norm_num
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn1 : (1 : ℝ) < n := by exact_mod_cast hn
  have hl := (Real.log_pos hn1).ne'
  have hR := separatedRank_pos ℝ (show 1 ≤ n by omega)
  have hn0 : (0 : ℝ) < n := by linarith
  unfold bestTicks
  rw [Real.log_div (by positivity) hR.ne', Real.log_pow]
  push_cast
  field_simp
  ring

/-- **THEOREM** (finite `n`, lower bound). For `n ≥ 2`, `ln R(n) / ln n³ ≥ 3/4`, from
`n^{9/4} ≤ R(n)` (`OmegaUpper.rpow_separatedOmega_le_separatedRank`). -/
theorem rankFraction_ge {n : ℕ} (hn : 2 ≤ n) :
    3 / 4 ≤ Real.log (Whole.separatedRank ℝ n : ℝ) / Real.log ((n : ℝ) ^ 3) := by
  have h1 := OmegaUpper.rpow_separatedOmega_le_separatedRank ℝ (show 1 ≤ n by omega)
  rw [OmegaNetworks.separatedOmega_real] at h1
  have hn1 : (1 : ℝ) < n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hl := Real.log_pos hn1
  have h2 := Real.log_le_log (by positivity) h1
  rw [Real.log_rpow hn0] at h2
  rw [Real.log_pow, le_div_iff₀ (by positivity)]
  push_cast
  linarith

end Fraction

end

end Unification.RegistrationCore

/-! ## 4. The merging record on the horizon -/

namespace Unification.RegistrationCore.HorizonPencil

open Landauer Jacobson Matrix

variable {d : ℕ}

noncomputable section

/-- The cross-section with `l` times as many registrars on the same area: density `l σ`. -/
def CrossSection.rescale {H : HorizonGeometry d} (C : CrossSection H) {l : ℝ} (hl : 0 < l) :
    CrossSection H where
  σ := l * C.σ
  σ_pos := mul_pos hl C.σ_pos
  start := C.start
  stop := C.stop
  area := C.area
  held k s := l * C.held k s
  density k s := by rw [C.density]; ring
  area_change := C.area_change

theorem CrossSection.rescale_σ {H : HorizonGeometry d} (C : CrossSection H) {l : ℝ}
    (hl : 0 < l) : (C.rescale hl).σ = l * C.σ := rfl

theorem CrossSection.rescale_gained {H : HorizonGeometry d} (C : CrossSection H) {l : ℝ}
    (hl : 0 < l) (k : Fin d → ℝ) : (C.rescale hl).gained k = l * C.gained k := by
  unfold CrossSection.gained; simp only [CrossSection.rescale]; ring

/-- **THEOREM** (the matter count is quadratic along null rays). With reversible emitters and the
named flux identification, `bits (t k) = t² bits k` on every null `k`, `t ≠ 0`: the heat law ties
the bits to `δQ = κ c (k·T k)`. -/
theorem LostRegistrars.bits_smul {H : HorizonGeometry d} {ι : Type*} (L : LostRegistrars H ι)
    (hR : L.Reversible) {k : Fin d → ℝ} (hk : IsNull k) {t : ℝ} (ht : t ≠ 0) :
    L.bits (t • k) = t ^ 2 * L.bits k := by
  have htk := (deltaA_smul H hk ht).1
  have h1 := L.heat_law hR (t • k) htk
  have h2 := L.heat_law hR k hk
  rw [H.heat_flux _ htk] at h1
  rw [H.heat_flux _ hk] at h2
  have scale : (t • k) ⬝ᵥ (H.T *ᵥ (t • k)) = t ^ 2 * (k ⬝ᵥ (H.T *ᵥ k)) := by
    rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring
  rw [scale] at h1
  have hT := horizon_TU_pos H
  have hl := Real.log_pos one_lt_two
  have : H.TU * Real.log 2 * L.bits (t • k) = H.TU * Real.log 2 * (t ^ 2 * L.bits k) := by
    nlinarith
  exact mul_left_cancel₀ (mul_pos hT hl).ne' this

namespace HorizonCut

variable {H : HorizonGeometry d} {ι : Type*} {L : LostRegistrars H ι} {C : CrossSection H}
  (Hc : HorizonCut L C)

/-- **NAMED HYPOTHESIS** (`MergingLaw θ`): on every null generator `k` the horizon record merges
the fraction `1 − θ k` of the information it absorbs (`HorizonRecord.MergesFraction`). For the
merging record with uniform classes it is a theorem with `θ = ln r / ln (r T)`
(`mergeRecord_fraction_uniform`); at the power law `N^w` cells, `θ = w / 3`
(`fraction_power`). A constant `θ` is the case `fun _ => θ`. -/
def MergingLaw (θ : (Fin d → ℝ) → ℝ) : Prop :=
  ∀ k, IsNull k → (Hc.pencil k).hist.MergesFraction (θ k) (Hc.pencil k).p (Hc.pencil k).q

/-- The record's entropy gain over the pencil of `k`. -/
def entropyGain (k : Fin d → ℝ) : ℝ :=
  shannonEntropy ((Hc.pencil k).hist.record (Hc.pencil k).q) -
    shannonEntropy ((Hc.pencil k).hist.record (Hc.pencil k).p)

variable {Hc}

/-- **THEOREM** (what is merged). Under the merging law the record of a null pencil merges
`(1 − θ) ln 2 · bits` nats. -/
theorem merged_eq {θ : (Fin d → ℝ) → ℝ} (hθ : Hc.MergingLaw θ) {k : Fin d → ℝ} (hk : IsNull k) :
    Hc.merged k = (1 - θ k) * (Real.log 2 * L.bits k) := by
  unfold merged; rw [hθ k hk, Hc.labels_are_lost k hk]

/-- **THEOREM** (what is kept). Under the merging law the record of a null pencil gains
`θ ln 2 · bits` nats. No saturation is used. -/
theorem entropyGain_eq {θ : (Fin d → ℝ) → ℝ} (hθ : Hc.MergingLaw θ) {k : Fin d → ℝ}
    (hk : IsNull k) : Hc.entropyGain k = θ k * (Real.log 2 * L.bits k) := by
  unfold entropyGain
  rw [(Hc.pencil k).hist.entropy_gain_of_fraction (Hc.pencil k).hpq (hθ k hk),
    Hc.labels_are_lost k hk]

/-- **THEOREM** (the split of the Clausius entropy). With reversible emitters and the named flux
identification, the record of a null pencil keeps `θ δQ / T_U` and merges `(1 − θ) δQ / T_U`:
the Clausius entropy of what crosses, `δQ / T_U`, split in the ratio `θ : 1 − θ`. Neither
saturation nor the balance is used. -/
theorem split_clausius {θ : (Fin d → ℝ) → ℝ} (hθ : Hc.MergingLaw θ) (hR : L.Reversible)
    {k : Fin d → ℝ} (hk : IsNull k) :
    Hc.entropyGain k = θ k * (H.deltaQ k / H.TU) ∧
      Hc.merged k = (1 - θ k) * (H.deltaQ k / H.TU) := by
  have hq : Real.log 2 * L.bits k = H.deltaQ k / H.TU := by
    rw [L.heat_law hR k hk]; field_simp [(horizon_TU_pos H).ne']
  exact ⟨by rw [entropyGain_eq hθ hk, hq], by rw [merged_eq hθ hk, hq]⟩

/-- **THEOREM** (the merged part is paid). The record of a null pencil exports at least
`k_B T (1 − θ) ln 2 · bits` (`heat_ge_flux` gives `(1 − θ) δQ` at `k_B T = T_U`). -/
theorem heat_ge_merging {θ : (Fin d → ℝ) → ℝ} (hθ : Hc.MergingLaw θ) {k : Fin d → ℝ}
    (hk : IsNull k) :
    (Hc.pencil k).bath.kT * ((1 - θ k) * (Real.log 2 * L.bits k)) ≤ Hc.heat k := by
  rw [← merged_eq hθ hk]; exact (Hc.pencil k).hist.heat_ge_merged _ _

/-- **THEOREM**. With reversible emitters and the record's bath at `k_B T = T_U`, the record of a
null pencil exports at least `(1 − θ) δQ`. -/
theorem heat_ge_flux {θ : (Fin d → ℝ) → ℝ} (hθ : Hc.MergingLaw θ) (hR : L.Reversible)
    {k : Fin d → ℝ} (hk : IsNull k) (hT : (Hc.pencil k).bath.kT = H.TU) :
    (1 - θ k) * H.deltaQ k ≤ Hc.heat k := by
  have h := heat_ge_merging hθ hk
  have hTU := (horizon_TU_pos H).ne'
  have hq : Real.log 2 * L.bits k = H.deltaQ k / H.TU := by
    rw [L.heat_law hR k hk]; field_simp
  rw [hT, hq] at h
  calc (1 - θ k) * H.deltaQ k = H.TU * ((1 - θ k) * (H.deltaQ k / H.TU)) := by field_simp
    _ ≤ Hc.heat k := h

/-! ### Branch (S): the horizon is saturated at both ends -/

/-- **THEOREM** (saturated horizon). If the record of a null pencil is saturated at both ends, the
registrars the cross-section gains are `θ` times the bits that cross:
`C.gained k = θ k · L.bits k`. -/
theorem gained_of_saturated {θ : (Fin d → ℝ) → ℝ} (hθ : Hc.MergingLaw θ) {k : Fin d → ℝ}
    (hk : IsNull k) (hs : Hc.SaturatedStart k) (hq : Hc.SaturatedStop k) :
    C.gained k = θ k * L.bits k := by
  have hg := Hc.growth_eq hk
  have he := entropyGain_eq hθ hk
  unfold entropyGain at he
  unfold SaturatedStart HorizonRecord.Saturated at hs
  unfold SaturatedStop HorizonRecord.Saturated at hq
  rw [← hs, ← hq, he, ← C.gained_eq hk] at hg
  have hl := (Real.log_pos one_lt_two).ne'
  apply mul_left_cancel₀ hl
  linarith

/-- **THEOREM** (the extra term). Saturated at both ends, the balance fails on a null pencil by
exactly the merged bits: `L.bits k − C.gained k = (1 − θ k) · L.bits k`. -/
theorem bits_sub_gained {θ : (Fin d → ℝ) → ℝ} (hθ : Hc.MergingLaw θ) {k : Fin d → ℝ}
    (hk : IsNull k) (hs : Hc.SaturatedStart k) (hq : Hc.SaturatedStop k) :
    L.bits k - C.gained k = (1 - θ k) * L.bits k := by
  rw [gained_of_saturated hθ hk hs hq]; ring

/-- **THEOREM**. Saturated at both ends, a null pencil that loses bits and does not keep all it
absorbs (`θ k ≠ 1`) does not balance. -/
theorem balance_fails_of_saturated {θ : (Fin d → ℝ) → ℝ} (hθ : Hc.MergingLaw θ) {k : Fin d → ℝ}
    (hk : IsNull k) (hs : Hc.SaturatedStart k) (hq : Hc.SaturatedStop k) (hθ1 : θ k ≠ 1)
    (hb : L.bits k ≠ 0) : L.bits k ≠ C.gained k := by
  intro h
  have := bits_sub_gained hθ hk hs hq
  rw [h, sub_self] at this
  rcases mul_eq_zero.1 this.symm with h1 | h1
  · exact hθ1 (by linarith)
  · exact hb (h ▸ h1)

/-- **THEOREM** (rescaled density). Saturated on every null pencil with a constant stored
fraction `θ > 0`, the matter count balances the cross-section with `1/θ` times as many
registrars per unit area: `RegistrationBalance L (C.rescale θ⁻¹)`. -/
theorem balance_rescaled {θ : ℝ} (hθ0 : 0 < θ) (hθ : Hc.MergingLaw fun _ => θ)
    (hS : Hc.HorizonSaturated) : RegistrationBalance L (C.rescale (inv_pos.2 hθ0)) := by
  intro k hk
  rw [CrossSection.rescale_gained, gained_of_saturated hθ hk (hS k hk).1 (hS k hk).2]
  field_simp

/-- **THEOREM** (a stored fraction that depends on the direction). Saturated on every null pencil,
if two null generators that both lose bits have different stored fractions, then no cross-section
count, at any density, balances the matter count. -/
theorem no_balance_of_varying {θ : (Fin d → ℝ) → ℝ} (hθ : Hc.MergingLaw θ)
    (hS : Hc.HorizonSaturated) {k₁ k₂ : Fin d → ℝ} (h₁ : IsNull k₁) (h₂ : IsNull k₂)
    (hb₁ : L.bits k₁ ≠ 0) (hb₂ : L.bits k₂ ≠ 0) (hne : θ k₁ ≠ θ k₂) (C' : CrossSection H) :
    ¬ RegistrationBalance L C' := by
  intro hB
  have key : ∀ k, IsNull k → L.bits k ≠ 0 → θ k = C.σ / C'.σ := by
    intro k hk hb
    have e1 := hB k hk
    rw [C'.gained_eq hk] at e1
    have e2 := gained_of_saturated hθ hk (hS k hk).1 (hS k hk).2
    rw [C.gained_eq hk, e1] at e2
    have hA : H.deltaA k ≠ 0 := by
      intro h0; rw [h0, mul_zero] at e1; exact hb e1
    have hσ' := C'.σ_pos.ne'
    have : C.σ = θ k * C'.σ := by
      have := mul_right_cancel₀ hA (show C.σ * H.deltaA k = (θ k * C'.σ) * H.deltaA k by
        rw [e2]; ring)
      exact this
    field_simp; linarith
  exact hne ((key k₁ h₁ hb₁).trans (key k₂ h₂ hb₂).symm)

/-! ### Branch (D): the capacity follows the area, the record does not fill it -/

/-- **THEOREM** (unsaturated end). Saturated at the start of a null pencil, the balance holds there
exactly when the record ends short of its capacity by the merged information,
`(1 − θ k) ln 2 · bits`. -/
theorem balance_at_iff_deficit {θ : (Fin d → ℝ) → ℝ} (hθ : Hc.MergingLaw θ) {k : Fin d → ℝ}
    (hk : IsNull k) (hs : Hc.SaturatedStart k) :
    L.bits k = C.gained k ↔ Hc.deficitStop k = (1 - θ k) * (Real.log 2 * L.bits k) := by
  rw [Hc.balance_at_iff hk, (Hc.pencil k).hist.growth_eq_info_iff (Hc.pencil k).hpq hs,
    ← merged_eq hθ hk]
  rfl

end HorizonCut

/-! ### Einstein's equation with a merging horizon record -/

section Capstone

variable {ι : Type*}

/-- **THEOREM**. Newton's constant at the density `σ / θ` is `θ / (4 ħ σ ln 2)`: `θ` times the
value at `σ`. -/
theorem newtonG_merging (ħ σ : ℝ) {θ : ℝ} (hθ : θ ≠ 0) :
    newtonG ħ (θ⁻¹ * σ * Real.log 2) = θ * newtonG ħ (σ * Real.log 2) := by
  unfold newtonG; field_simp

end Capstone

/-! ### Obstructions on the whole null cone -/

namespace HorizonCut

variable {H : HorizonGeometry d} {ι : Type*} {L : LostRegistrars H ι} {C : CrossSection H}

/-- **THEOREM** (obstruction: uniform labels). With reversible emitters and the named flux
identification, if on every null generator the information the record absorbs is the logarithm
of a natural number (a label uniform on finitely many histories, as in `mergeRecord` with
`uniformHist`, whose absorbed information is `ln |H|`), then no null pencil loses a bit. The
absorbed information `ln 2 · bits (t k) = t² ln 2 · bits k` takes uncountably many values along a
ray, the logarithms of natural numbers countably many. -/
theorem bits_eq_zero_of_log_nat (Hc : HorizonCut L C) (hR : L.Reversible)
    (hlog : ∀ k, IsNull k → ∃ N : ℕ,
      (Hc.pencil k).hist.condInfo (Hc.pencil k).p (Hc.pencil k).q = Real.log N) :
    ∀ k, IsNull k → L.bits k = 0 := by
  intro k hk
  have := eq_zero_of_countable_ray (Set.countable_range fun N : ℕ => Real.log N)
    (c := Real.log 2 * L.bits k) fun t ht => by
      have htk := (deltaA_smul H hk ht).1
      obtain ⟨N, hN⟩ := hlog _ htk
      rw [Hc.labels_are_lost _ htk, L.bits_smul hR hk ht] at hN
      exact ⟨N, hN.symm.trans (by ring)⟩
  exact (mul_eq_zero.1 this).resolve_left (Real.log_pos one_lt_two).ne'

end HorizonCut

/-! ### Exponents: bits against area -/

/-- **THEOREM**. With `A = N²` cells of the cut, `N^{9/4}` registrations are `A^{9/8}`. -/
theorem nine_fourths_of_area {N : ℝ} (hN : 0 ≤ N) :
    (N ^ (2 : ℝ)) ^ ((9 : ℝ) / 8) = N ^ ((9 : ℝ) / 4) := by
  rw [← Real.rpow_mul hN]; norm_num

/-- **THEOREM**. With `R = A` registrations, `R^{4/3}` histories: `(R^{3/4})³ = R^{9/4}`; so if the
registrations are the cut's registrars, the histories crossing are `A^{4/3}`. -/
theorem histories_of_registrations {A : ℝ} (hA : 0 ≤ A) :
    (A ^ ((4 : ℝ) / 9)) ^ (3 : ℝ) = A ^ ((4 : ℝ) / 3) ∧
      (A ^ ((4 : ℝ) / 9)) ^ ((9 : ℝ) / 4) = A := by
  constructor
  · rw [← Real.rpow_mul hA]; norm_num
  · rw [← Real.rpow_mul hA]; norm_num

/-- **THEOREM** (an exponent other than `1` is not an area law). If `α ≠ 1`, no `σ` makes
`A^α = σ A` for every `A > 0`. -/
theorem not_area_law_of_exponent {α : ℝ} (hα : α ≠ 1) : ¬ ∃ σ : ℝ, ∀ A : ℝ, 0 < A → A ^ α = σ * A := by
  rintro ⟨σ, h⟩
  have h1 := h 1 one_pos
  rw [Real.one_rpow, mul_one] at h1
  have h2 := h 2 two_pos
  rw [← h1, one_mul] at h2
  have : Real.log ((2 : ℝ) ^ α) = Real.log 2 := by rw [h2]
  rw [Real.log_rpow two_pos] at this
  exact hα (mul_right_cancel₀ (Real.log_pos one_lt_two).ne' (by linarith))

/-- **THEOREM** (a logarithm is not an area law). No `σ` makes `b ln A = σ A` for every `A > 0`
unless `b = 0`. -/
theorem not_area_law_of_log {b : ℝ} (hb : b ≠ 0) :
    ¬ ∃ σ : ℝ, ∀ A : ℝ, 0 < A → b * Real.log A = σ * A := by
  rintro ⟨σ, h⟩
  have h1 := h 1 one_pos
  rw [Real.log_one, mul_zero] at h1
  have h2 := h 2 two_pos
  have hσ0 : σ = 0 := by linarith
  rw [hσ0, zero_mul] at h2
  exact (mul_ne_zero hb (Real.log_pos one_lt_two).ne') h2

/-- **THEOREM** (obstruction: a power law between what crosses and what is held). With reversible
emitters and the named flux identification, if on every null generator with `δA ≥ 0` the bits
that cross are `b · gained^α` with `b > 0` and `α ≠ 1`, then `δA = 0` on every such generator.
Both counts scale as `t²` along a null ray (`bits_smul`, `deltaA_smul`); `t² = t^{2α}` fails at
`t = 2`. -/
theorem power_law_vanish {H : HorizonGeometry d} {ι : Type*} (L : LostRegistrars H ι)
    (C : CrossSection H) (hR : L.Reversible) {b α : ℝ} (hb : 0 < b) (hα : α ≠ 1)
    (hpow : ∀ k, IsNull k → 0 ≤ H.deltaA k → L.bits k = b * C.gained k ^ α) :
    ∀ k, IsNull k → 0 ≤ H.deltaA k → H.deltaA k = 0 := by
  intro k hk hA
  obtain ⟨h2k, hδ⟩ := deltaA_smul H hk (two_ne_zero : (2 : ℝ) ≠ 0)
  have hA2 : 0 ≤ H.deltaA ((2 : ℝ) • k) := by rw [hδ]; positivity
  have e1 := hpow _ h2k hA2
  have e0 := hpow k hk hA
  rw [L.bits_smul hR hk two_ne_zero, C.gained_eq h2k, hδ] at e1
  rw [C.gained_eq hk] at e0
  have hg : 0 ≤ C.σ * H.deltaA k := mul_nonneg C.σ_pos.le hA
  rw [show C.σ * ((2 : ℝ) ^ 2 * H.deltaA k) = (2 : ℝ) ^ 2 * (C.σ * H.deltaA k) by ring,
    Real.mul_rpow (by positivity) hg, e0] at e1
  -- `4 b g^α = b 4^α g^α`.
  have hne : ((2 : ℝ) ^ 2) ^ α ≠ (2 : ℝ) ^ 2 := by
    intro h
    have : Real.log (((2 : ℝ) ^ 2) ^ α) = Real.log ((2 : ℝ) ^ 2) := by rw [h]
    rw [Real.log_rpow (by positivity)] at this
    have hl : Real.log ((2 : ℝ) ^ 2) ≠ 0 := (Real.log_pos (by norm_num)).ne'
    exact hα (mul_right_cancel₀ hl (by linarith))
  have hz : (C.σ * H.deltaA k) ^ α = 0 := by
    have : b * (C.σ * H.deltaA k) ^ α * ((2 : ℝ) ^ 2 - ((2 : ℝ) ^ 2) ^ α) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact (mul_eq_zero.1 h).resolve_left hb.ne'
    · exact absurd (by linarith : ((2 : ℝ) ^ 2) ^ α = (2 : ℝ) ^ 2) hne
  rcases (Real.rpow_eq_zero_iff_of_nonneg hg).1 hz with ⟨h0, -⟩
  exact (mul_eq_zero.1 h0).resolve_left C.σ_pos.ne'

/-- **THEOREM** (obstruction: a logarithmic law). With reversible emitters and the named flux
identification, if on every null generator with `δA ≥ 0` the bits that cross are
`b ln (gained)` with `b ≠ 0`, then `δA = 0` on every such generator. -/
theorem log_law_vanish {H : HorizonGeometry d} {ι : Type*} (L : LostRegistrars H ι)
    (C : CrossSection H) (hR : L.Reversible) {b : ℝ} (hb : b ≠ 0)
    (hlog : ∀ k, IsNull k → 0 ≤ H.deltaA k → L.bits k = b * Real.log (C.gained k)) :
    ∀ k, IsNull k → 0 ≤ H.deltaA k → H.deltaA k = 0 := by
  intro k hk hA
  have scale : ∀ t : ℝ, 1 < t → Real.log (t ^ 2) + Real.log (C.gained k) =
      t ^ 2 * Real.log (C.gained k) ∨ C.gained k = 0 := by
    intro t ht
    obtain ⟨htk, hδ⟩ := deltaA_smul H hk (by linarith : t ≠ 0)
    have hAt : 0 ≤ H.deltaA (t • k) := by rw [hδ]; positivity
    have e1 := hlog _ htk hAt
    have e0 := hlog k hk hA
    rw [L.bits_smul hR hk (by linarith), C.gained_eq htk, hδ, e0] at e1
    rcases (mul_nonneg C.σ_pos.le hA).eq_or_lt with h0 | hpos
    · right; rw [C.gained_eq hk]; exact h0.symm
    · left
      rw [show C.σ * (t ^ 2 * H.deltaA k) = t ^ 2 * (C.σ * H.deltaA k) by ring,
        Real.log_mul (by positivity) hpos.ne'] at e1
      rw [C.gained_eq hk] at e1 ⊢
      exact mul_left_cancel₀ hb (by linear_combination e1.symm)
  rcases scale 2 one_lt_two with h2 | h0
  · rcases scale 3 (by norm_num) with h3 | h0
    · -- `ln g = ln 4 / 3` and `ln g = ln 9 / 8`, and `8 ln 4 ≠ 3 ln 9`.
      exfalso
      norm_num at h2 h3
      have e : Real.log ((4 : ℝ) ^ 8) = Real.log ((9 : ℝ) ^ 3) := by
        rw [Real.log_pow, Real.log_pow]; push_cast; linarith
      have := Real.log_injOn_pos (Set.mem_Ioi.2 (by positivity)) (Set.mem_Ioi.2 (by positivity)) e
      norm_num at this
    · rw [C.gained_eq hk] at h0; exact (mul_eq_zero.1 h0).resolve_left C.σ_pos.ne'
  · rw [C.gained_eq hk] at h0; exact (mul_eq_zero.1 h0).resolve_left C.σ_pos.ne'

end

end Unification.RegistrationCore.HorizonPencil

/-! ## 5. Saturation from the finite cut -/

namespace Unification.RegistrationCore

open Landauer Finset

noncomputable section

section Saturation

/-- **THEOREM** (the equality case of `log |B|`). A distribution supported on a nonempty finset `B`
has entropy exactly `ln |B|` if and only if it is uniform on `B`. -/
theorem shannonEntropy_eq_log_card_iff {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (q : ProbDist Ω)
    (B : Finset Ω) (hB : B.Nonempty) (hsupp : ∀ x ∉ B, q.prob x = 0) :
    shannonEntropy q = Real.log (B.card : ℝ) ↔ ∀ x ∈ B, q.prob x = (B.card : ℝ)⁻¹ := by
  have hn : (0 : ℝ) < B.card := Nat.cast_pos.2 hB.card_pos
  have hS : shannonEntropy q = ∑ x ∈ B, Real.negMulLog (q.prob x) := by
    unfold shannonEntropy
    refine (Finset.sum_subset (subset_univ B) fun x _ hx => ?_).symm
    rw [hsupp x hx, Real.negMulLog_zero]
  have hsum : ∑ x ∈ B, q.prob x = 1 := by
    rw [← q.sum_eq_one]
    exact Finset.sum_subset (subset_univ B) fun x _ hx => hsupp x hx
  set g : Ω → ℝ := fun x => (B.card : ℝ)⁻¹ - q.prob x -
    (Real.negMulLog (q.prob x) - q.prob x * Real.log B.card) with hgdef
  have key : ∀ x, 0 < q.prob x →
      q.prob x * Real.log ((B.card : ℝ)⁻¹ / q.prob x) =
        Real.negMulLog (q.prob x) - q.prob x * Real.log B.card := by
    intro x hpos
    rw [Real.log_div (inv_pos.2 hn).ne' hpos.ne', Real.log_inv, Real.negMulLog]; ring
  have h3 : ∀ x, 0 < q.prob x →
      q.prob x * ((B.card : ℝ)⁻¹ / q.prob x - 1) = (B.card : ℝ)⁻¹ - q.prob x := by
    intro x hpos; field_simp
  have hg : ∀ x, 0 ≤ g x := by
    intro x
    rcases (q.nonneg x).eq_or_lt with h0 | hpos
    · simp only [hgdef, ← h0, Real.negMulLog_zero, zero_mul, sub_zero]; positivity
    · have hr : 0 < (B.card : ℝ)⁻¹ / q.prob x := by positivity
      have h2 := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hr) hpos.le
      rw [key x hpos, h3 x hpos] at h2
      simp only [hgdef]; linarith
  have hsumg : ∑ x ∈ B, g x = Real.log B.card - shannonEntropy q := by
    simp only [hgdef, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul,
      hsum, ← hS]
    field_simp; ring
  constructor
  · intro hH x hx
    have hz : ∑ x ∈ B, g x = 0 := by rw [hsumg, hH, sub_self]
    have hgx := (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => hg y)).1 hz x hx
    rcases (q.nonneg x).eq_or_lt with h0 | hpos
    · exfalso
      simp only [hgdef, ← h0, Real.negMulLog_zero, zero_mul, sub_zero] at hgx
      exact (inv_pos.2 hn).ne' hgx
    · by_contra hne
      have hr : 0 < (B.card : ℝ)⁻¹ / q.prob x := by positivity
      have hr1 : (B.card : ℝ)⁻¹ / q.prob x ≠ 1 := by
        intro h1; apply hne; rw [div_eq_one_iff_eq hpos.ne'] at h1; exact h1.symm
      have h2 := mul_lt_mul_of_pos_left (Real.log_lt_sub_one_of_pos hr hr1) hpos
      rw [key x hpos, h3 x hpos] at h2
      simp only [hgdef] at hgx; linarith
  · intro hU
    have : q = ProbDist.uniformOn B hB := by
      ext x
      by_cases hx : x ∈ B
      · simp [ProbDist.uniformOn, hx, hU x hx]
      · simp [ProbDist.uniformOn, hx, hsupp x hx]
    rw [this, shannonEntropy_uniformOn]

/-- **THEOREM** (saturation of a finite cut). A record whose content at step `k` lies in the finite
set `states k`, with capacity `ln |states k|` (`HorizonRecord.ofStates`), is saturated at `k`
exactly when its law is uniform on `states k`: every distinguishable state of the cut carries
the same weight. -/
theorem HorizonRecord.ofStates_saturated_iff {bath : ThermalBath} {R β : Type*} [Fintype R]
    [DecidableEq R] [Fintype β] [DecidableEq β] (Hs : CorrRecordHistory bath R β)
    (states : ℕ → Finset R) (hne : ∀ k, (states k).Nonempty)
    (hsupp : ∀ k, ∀ r ∉ states k, (Hs.record k).prob r = 0) (k : ℕ) :
    (HorizonRecord.ofStates Hs states hne hsupp).Saturated k ↔
      ∀ r ∈ states k, (Hs.record k).prob r = ((states k).card : ℝ)⁻¹ :=
  shannonEntropy_eq_log_card_iff _ _ (hne k) (hsupp k)

open MergingRecord

variable {R₀ H κ : Type} [Fintype R₀] [DecidableEq R₀] [Fintype H] [DecidableEq H]
  [Fintype κ] [DecidableEq κ]

theorem push_prob_eq_zero_of_not_written (f : H → κ) (ν : ProbDist H) {c : κ}
    (hc : c ∉ written f) : (pushDist f ν).prob c = 0 := by
  rw [pushDist_prob]
  change ∑ x ∈ fibre f c, ν.prob x = 0
  rw [fibre_eq_empty_of_not_mem hc, Finset.sum_empty]

/-- **THEOREM** (the merging record is a finite cut). If `μ₀` lives on `S₀`, the record after the
registration lives on `S₀ × (cells written)`, a set of `|S₀| · r` states. -/
theorem mergeRecord_support_one (bath : ThermalBath) (f : H → κ) (μ₀ : ProbDist R₀)
    (ν : ProbDist H) (c₀ : κ) (h₀ : H) (cap₀ cap₁ : ℝ) (hc₀ hc₁) (S₀ : Finset R₀)
    (hS₀ : ∀ r ∉ S₀, μ₀.prob r = 0) :
    (∀ x ∉ S₀ ×ˢ written f,
        ((mergeRecord bath f μ₀ ν c₀ h₀ cap₀ cap₁ hc₀ hc₁).record 1).prob x = 0) ∧
      (S₀ ×ˢ written f).card = S₀.card * registrations f := by
  refine ⟨fun x hx => ?_, Finset.card_product _ _⟩
  change ((mergeHistory bath f μ₀ ν c₀ h₀).record (0 + 1)).prob x = 0
  rw [mergeHistory_record_succ]
  simp only [ProbDist.prod]
  rcases Finset.mem_product.not.1 hx |> not_and_or.1 with h | h
  · rw [hS₀ _ h, zero_mul]
  · rw [push_prob_eq_zero_of_not_written f ν h, mul_zero]

/-- **THEOREM** (saturation after a registration). Saturated at the start (`H(μ₀) = cap₀`), with
the capacity after the registration `cap₀ + ln r` (the cut's distinguishable states multiplied by
the `r` cells written), the merging record is saturated after the registration exactly when the
written cells carry `ln r`, that is, exactly when they are equally likely. -/
theorem mergeRecord_saturated_one_iff [Nonempty H] (bath : ThermalBath) (f : H → κ)
    (μ₀ : ProbDist R₀) (ν : ProbDist H) (c₀ : κ) (h₀ : H) (cap₀ : ℝ) (hc₀ hc₁)
    (h0 : shannonEntropy μ₀ = cap₀) :
    (mergeRecord bath f μ₀ ν c₀ h₀ cap₀ (cap₀ + Real.log (registrations f : ℝ)) hc₀ hc₁).Saturated 1 ↔
      ∀ c ∈ written f, (pushDist f ν).prob c = ((registrations f : ℝ))⁻¹ := by
  unfold HorizonRecord.Saturated
  rw [mergeRecord_entropy_one, mergeRecord_cap_one, h0, add_right_inj]
  exact shannonEntropy_eq_log_card_iff _ (written f) (Finset.univ_nonempty.image f)
    (fun c hc => push_prob_eq_zero_of_not_written f ν hc)

/-- **THEOREM** (saturation from the merging law). Equally weighted histories, uniform classes,
and a start uniform on the cut's states `S₀`: the merging record with the finite-cut capacities
`ln |S₀|` and `ln (|S₀| · r)` is saturated before and after the registration. -/
theorem mergeRecord_saturated_of_uniform [Nonempty H] (bath : ThermalBath) {f : H → κ} {T : ℕ}
    (hT : ∀ c ∈ written f, (fibre f c).card = T) (S₀ : Finset R₀) (hS : S₀.Nonempty) (c₀ : κ)
    (h₀ : H) (hc₀ hc₁) :
    (mergeRecord bath f (ProbDist.uniformOn S₀ hS) (uniformHist H) c₀ h₀
        (Real.log (S₀.card : ℝ)) (Real.log (S₀.card : ℝ) + Real.log (registrations f : ℝ))
        hc₀ hc₁).Saturated 0 ∧
      (mergeRecord bath f (ProbDist.uniformOn S₀ hS) (uniformHist H) c₀ h₀
        (Real.log (S₀.card : ℝ)) (Real.log (S₀.card : ℝ) + Real.log (registrations f : ℝ))
        hc₀ hc₁).Saturated 1 := by
  have h0 := shannonEntropy_uniformOn S₀ hS
  refine ⟨?_, ?_⟩
  · unfold HorizonRecord.Saturated
    rw [mergeRecord_entropy_zero, mergeRecord_cap_zero, h0]
  · unfold HorizonRecord.Saturated
    rw [mergeRecord_entropy_one, mergeRecord_cap_one, h0, (push_uniformHist_uniform hT).1]

/-- The readout of three equally weighted histories into two cells, one of class size `1` and one
of class size `2`. -/
def unequalReadout : Fin 3 → Bool := fun x => decide (x = 0)

theorem unequalReadout_registrations : registrations unequalReadout = 2 := by decide

theorem unequalReadout_entropy :
    shannonEntropy (pushDist unequalReadout (uniformHist (Fin 3))) =
      Real.log 3 - (2 / 3) * Real.log 2 := by
  rw [shannonEntropy_push_uniformHist, Fintype.sum_bool]
  have h1 : (fibre unequalReadout true).card = 1 := by decide
  have h2 : (fibre unequalReadout false).card = 2 := by decide
  rw [h1, h2]
  simp only [Fintype.card_fin, Nat.cast_one, Nat.cast_ofNat, Real.log_one, mul_zero, zero_add]
  ring

theorem unequalReadout_entropy_lt : Real.log 3 - (2 / 3) * Real.log 2 < Real.log 2 := by
  have h : Real.log ((3 : ℝ) ^ 3) < Real.log ((2 : ℝ) ^ 5) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  rw [Real.log_pow, Real.log_pow] at h
  push_cast at h
  linarith

/-- **THEOREM** (saturation does not follow from the registration core alone). There is a merging
record of three equally weighted histories into two cells (`unequalReadout`) whose capacities are
the finite cut's own (`ln 1` before, `ln (1 · r)` after, `r = 2` cells written), saturated before
the registration and not after it: the cells are not equally likely (classes of sizes `1` and `2`). -/
theorem unequal_classes_unsaturated (bath : ThermalBath) :
    ∃ Hr : HorizonRecord bath (Unit × Bool) (Fin 3),
      Hr.cap 0 = Real.log (1 : ℕ) ∧ Hr.cap 1 = Real.log ((1 * registrations unequalReadout : ℕ)) ∧
      Hr.Saturated 0 ∧ ¬ Hr.Saturated 1 ∧ ¬ Hr.MergeFree 0 1 := by
  have hl := Real.log_pos one_lt_two
  have hE := unequalReadout_entropy
  have hlt := unequalReadout_entropy_lt
  have hc₀ : shannonEntropy (ProbDist.pointMass ()) ≤ 0 := by rw [shannonEntropy_pointMass]
  have hc₁ : shannonEntropy (ProbDist.pointMass ()) +
      shannonEntropy (pushDist unequalReadout (uniformHist (Fin 3))) ≤ Real.log 2 := by
    rw [shannonEntropy_pointMass, hE]; linarith
  refine ⟨mergeRecord bath unequalReadout (ProbDist.pointMass ()) (uniformHist (Fin 3)) false 0
    0 (Real.log 2) hc₀ hc₁, ?_, ?_, ?_, ?_, ?_⟩
  · simp [mergeRecord_cap_zero]
  · rw [mergeRecord_cap_one, unequalReadout_registrations]; norm_num
  · unfold HorizonRecord.Saturated
    rw [mergeRecord_entropy_zero, mergeRecord_cap_zero, shannonEntropy_pointMass]
  · unfold HorizonRecord.Saturated
    rw [mergeRecord_entropy_one, mergeRecord_cap_one, shannonEntropy_pointMass, hE]
    intro h; linarith
  · rw [mergeRecord_mergeFree_iff]
    intro hinj
    have : (1 : Fin 3) = 2 := hinj (by simp [uniformHist, ProbDist.uniformOn])
      (by simp [uniformHist, ProbDist.uniformOn]) (by decide)
    exact absurd this (by decide)

end Saturation

end

end Unification.RegistrationCore

/-! ## 6. A witness: both branches are inhabited with a merging horizon record -/

namespace Unification.RegistrationCore.HorizonPencil

open Landauer Jacobson Matrix

variable {d : ℕ}

noncomputable section

/-- Parameters of the merging witness: the stored fraction `θ ∈ [0, 1]` and the factor `l ≥ θ` by
which the cross-section's registrar density is multiplied. `l = θ` gives branch S (saturated at
both ends), `l = 1` branch D (the balance at the witness's own density). -/
structure MergeParams where
  θ : ℝ
  l : ℝ
  θ_nonneg : 0 ≤ θ
  θ_le_one : θ ≤ 1
  l_pos : 0 < l
  θ_le_l : θ ≤ l

namespace WitnessData

variable (W : WitnessData) (P : MergeParams)

theorem mh₀_nonneg : 0 ≤ Real.log 2 * (P.l * W.σ * W.A₀) := W.h₀At_nonneg (mul_pos P.l_pos W.σ_pos)

theorem ma_nonneg [NeZero d] (k : Fin d → ℝ) :
    0 ≤ P.θ * (Real.log 2 * (W.σ * (W.horizon d).deltaA k)) := mul_nonneg P.θ_nonneg (W.h₁_nonneg k)

theorem mb_nonneg [NeZero d] (k : Fin d → ℝ) :
    0 ≤ (1 - P.θ) * (Real.log 2 * (W.σ * (W.horizon d).deltaA k)) :=
  mul_nonneg (by linarith [P.θ_le_one]) (W.h₁_nonneg k)

/-- The record's content before the crossing: entropy `ln 2 · l σ A₀`. -/
abbrev mμ₀ : ProbDist (Fin (entN (W.mh₀_nonneg P) + 1)) := W.μ₀At (mul_pos P.l_pos W.σ_pos)

/-- The class part of the crossing history: entropy `θ ln 2 σ δA(k)`. -/
def ma [NeZero d] (k : Fin d → ℝ) : ProbDist (Fin (entN (W.ma_nonneg P k) + 1)) := entDist _

/-- The part merged within the class: entropy `(1 − θ) ln 2 σ δA(k)`. -/
def mb [NeZero d] (k : Fin d → ℝ) : ProbDist (Fin (entN (W.mb_nonneg P k) + 1)) := entDist _

/-- Capacity before the crossing, `ln 2 · l σ A₀`. -/
abbrev mcap₀ : ℝ := W.cap₀At (P.l * W.σ)

/-- Capacity after the crossing, `ln 2 · l σ (A₀ + δA(k))`. -/
abbrev mcap₁ [NeZero d] (k : Fin d → ℝ) : ℝ := W.cap₁At (P.l * W.σ) k

theorem mμ₀_entropy : shannonEntropy (W.mμ₀ P) = W.mcap₀ P := W.μ₀At_entropy _

theorem mpush_entropy [NeZero d] (k : Fin d → ℝ) :
    shannonEntropy (pushDist Prod.fst ((W.ma P k).prod (W.mb P k))) =
      P.θ * (Real.log 2 * (W.σ * (W.horizon d).deltaA k)) := by
  change shannonEntropy (fstDist _) = _; rw [fstDist_prod]; exact entDist_entropy _

theorem mν_entropy [NeZero d] (k : Fin d → ℝ) :
    shannonEntropy ((W.ma P k).prod (W.mb P k)) =
      Real.log 2 * (W.σ * (W.horizon d).deltaA k) := by
  rw [shannonEntropy_prod]; unfold ma mb; rw [entDist_entropy, entDist_entropy]; ring

theorem m_hc₁ [NeZero d] (k : Fin d → ℝ) :
    shannonEntropy (W.mμ₀ P) + shannonEntropy (pushDist Prod.fst ((W.ma P k).prod (W.mb P k))) ≤
      W.mcap₁ P k := by
  rw [W.mμ₀_entropy, W.mpush_entropy]
  have h := mul_le_mul_of_nonneg_right P.θ_le_l (W.h₁_nonneg (d := d) k); nlinarith

/-- The cross-section with `l σ` registrars per unit area. -/
def mCrossSection (d : ℕ) [NeZero d] : CrossSection (W.horizon d) := (W.crossSection d).rescale P.l_pos

/-- **The merging witness's horizon cut.** Capacities `ln 2 ×` the registrars held at each end
and the lost-label identification are proved. -/
def mcut [NeZero d] : HorizonCut (W.lost d) (W.mCrossSection P d) :=
  W.cutAt (W.mCrossSection P d) (fun _ => by simp [mCrossSection, CrossSection.rescale, crossSection])
    (fun _ => Prod.fst) (fun k => (W.ma P k).prod (W.mb P k)) (fun _ => 0) (fun _ => (0, 0))
    (W.mν_entropy P) (W.m_hc₁ P)

/-- The record of the pencil of `k`: it writes the class (the first component) of the crossing
history and merges the second. -/
def mPencilRecord [NeZero d] (k : Fin d → ℝ) : PencilRecord := (W.mcut P (d := d)).pencil k

/-- **THEOREM**. The merging witness satisfies the merging law with stored fraction `θ`. -/
theorem mcut_mergingLaw [NeZero d] : (W.mcut P (d := d)).MergingLaw fun _ => P.θ := fun k _ => by
  change (mergeRecord W.bath Prod.fst (W.mμ₀ P) ((W.ma P k).prod (W.mb P k)) 0 (0, 0)
    (W.mcap₀ P) (W.mcap₁ P k) (W.mμ₀_entropy P).le (W.m_hc₁ P k)).MergesFraction P.θ 0 1
  rw [HorizonRecord.MergesFraction, mergeRecord_mergedInfo, mergeRecord_condInfo,
    W.mν_entropy, W.mpush_entropy]; ring

theorem mcut_saturatedStart [NeZero d] (k : Fin d → ℝ) : (W.mcut P (d := d)).SaturatedStart k :=
  W.cutAt_saturatedStart _ _ _ _ _ _ _ _ k

/-- **THEOREM**. The witness's record ends short of its capacity by `(l − θ) ln 2 σ δA(k)`. -/
theorem mcut_deficitStop [NeZero d] (k : Fin d → ℝ) :
    (W.mcut P (d := d)).deficitStop k =
      (P.l - P.θ) * (Real.log 2 * (W.σ * (W.horizon d).deltaA k)) :=
  (W.cutAt_deficitStop _ _ _ _ _ _ _ _ k).trans <| by
    change W.mcap₁ P k - (W.mcap₀ P + _) = _; rw [W.mpush_entropy]; ring

/-- **THEOREM** (branch S in the witness). With `l = θ` the record is saturated at both ends of
every null pencil. -/
theorem mcut_saturated [NeZero d] (hl : P.l = P.θ) : (W.mcut P (d := d)).HorizonSaturated :=
  fun k _ => ⟨W.mcut_saturatedStart P k, (HorizonRecord.saturated_iff _ _).2 <| by
    change (W.mcut P (d := d)).deficitStop k = 0; rw [W.mcut_deficitStop P k, hl]; ring⟩

/-- **THEOREM** (branch D in the witness). With `l = 1` the matter count balances the
cross-section. -/
theorem mcut_balance [NeZero d] (hl : P.l = 1) :
    RegistrationBalance (W.lost d) (W.mCrossSection P d) := fun k hk => by
  rw [mCrossSection, CrossSection.rescale_gained, hl, one_mul]; exact W.balance k hk

end WitnessData

/-- A null generator in every dimension `d ≥ 3`: `e₀ + e₁`. -/
theorem exists_null {d : ℕ} (hd : 3 ≤ d) : ∃ k : Fin d → ℝ, IsNull k :=
  ⟨_, isNull_time_add_space hd ⟨1, by omega⟩ (by simp) 1 (by norm_num)⟩

/-- **THEOREM** (every branch is inhabited). For every `d ≥ 3`, every stored fraction `0 ≤ θ ≤ 1` and
every `l ≥ θ`, `l > 0`, there are a horizon field, reversible matter counts with positive bits on
every null generator, cross-sections of the density `l σ` and horizon cuts, with every named field
proved. Every record is saturated at the start, merges with stored fraction `θ`, and ends short of
its capacity by `(l − θ) ln 2 · bits`. Einstein's equation holds with the coupling of the density `σ`
and of no other.
* `l = θ` (branch S): saturated at both ends. For `θ < 1` Einstein's equation then fails at the
  cross-section's own density.
* `l = 1` (branch D): the balance holds. For `θ < 1` no record is saturated at its end.
* `l = θ = 1`: both. These are the hypotheses of the capstones of `Saturation.lean`. -/
theorem merging_inhabited {d : ℕ} (hd : 3 ≤ d) (P : MergeParams) :
    ∃ (F : SpacetimeHorizonField Unit d) (L : ∀ x, LostRegistrars (F.horizon x) Unit)
      (C : ∀ x, CrossSection (F.horizon x)) (Hc : ∀ x, HorizonCut (L x) (C x)) (σ : ℝ),
      0 < σ ∧ (∀ x, (C x).σ = P.l * σ) ∧ (∀ x, (L x).Reversible) ∧
      (∀ x k, IsNull k → 0 < (L x).bits k) ∧
      (∀ x k, IsNull k → (Hc x).SaturatedStart k) ∧ (∀ x, (Hc x).MergingLaw fun _ => P.θ) ∧
      (∀ x k, IsNull k → (Hc x).deficitStop k = (P.l - P.θ) * (Real.log 2 * (L x).bits k)) ∧
      (P.l = P.θ → ∀ x, (Hc x).HorizonSaturated) ∧
      (P.l = 1 → ∀ x, RegistrationBalance (L x) (C x)) ∧
      ∀ σ' : ℝ, 0 < σ' → (F.FieldEquation σ' ↔ σ' = σ) := by
  have : NeZero d := ⟨by omega⟩
  let W := unitData
  refine ⟨W.field d, fun _ => W.lost d, fun _ => W.mCrossSection P d, fun _ => W.mcut P, W.σ,
    W.σ_pos, fun _ => rfl, fun _ => W.lost_reversible, fun _ _ hk => W.lost_bits_pos hk,
    fun _ k _ => W.mcut_saturatedStart P k, fun _ => W.mcut_mergingLaw P,
    fun _ k _ => (W.mcut_deficitStop P k).trans
      (congrArg (fun b => (P.l - P.θ) * (Real.log 2 * b)) (W.lost_bits k).symm), fun h _ => W.mcut_saturated P h,
    fun h _ => W.mcut_balance P h, fun σ' h' => ⟨fun e => ?_, ?_⟩⟩
  · obtain ⟨k, hk⟩ := exists_null hd
    have hb := (balance_iff_einstein hd (W.field d) (fun _ => W.lost d)
      (fun _ => (W.crossSection d).rescale (div_pos h' W.σ_pos)) h'
      (fun _ => div_mul_cancel₀ _ W.σ_pos.ne') (fun _ => W.lost_reversible)).2 e () k hk
    replace hb := (hb.trans (CrossSection.rescale_gained _ _ k)).trans
      (congrArg (σ' / W.σ * ·) (W.balance k hk).symm)
    exact (div_eq_one_iff_eq W.σ_pos.ne').1
      (mul_right_cancel₀ (W.lost_bits_pos hk).ne' (hb.symm.trans (one_mul _).symm))
  · rintro rfl
    exact W.einstein_direct

end

end Unification.RegistrationCore.HorizonPencil

#print axioms Unification.RegistrationCore.push_merge
#print axioms Unification.RegistrationCore.mergeHistory_record_zero
#print axioms Unification.RegistrationCore.mergeHistory_record_succ
#print axioms Unification.RegistrationCore.mergeRecord_cap_zero
#print axioms Unification.RegistrationCore.mergeRecord_cap_one
#print axioms Unification.RegistrationCore.mergeRecord_entropy_zero
#print axioms Unification.RegistrationCore.mergeRecord_entropy_one
#print axioms Unification.RegistrationCore.mergeRecord_condInfo
#print axioms Unification.RegistrationCore.mergeRecord_mergedInfo
#print axioms Unification.RegistrationCore.mergeRecord_mergeFree_iff
#print axioms Unification.RegistrationCore.uniformHist_entropy
#print axioms Unification.RegistrationCore.push_uniformHist_prob
#print axioms Unification.RegistrationCore.negMulLog_mul_inv
#print axioms Unification.RegistrationCore.shannonEntropy_push_uniformHist
#print axioms Unification.RegistrationCore.merged_uniformHist
#print axioms Unification.RegistrationCore.push_uniformHist_le
#print axioms Unification.RegistrationCore.merged_uniformHist_ge
#print axioms Unification.RegistrationCore.push_uniformHist_uniform
#print axioms Unification.RegistrationCore.HorizonRecord.entropy_gain_of_fraction
#print axioms Unification.RegistrationCore.mergeRecord_fraction_uniform
#print axioms Unification.RegistrationCore.fraction_power
#print axioms Unification.RegistrationCore.fraction_nine_fourths
#print axioms Unification.RegistrationCore.storedFraction_pow_two
#print axioms Unification.RegistrationCore.rankFraction_tendsto
#print axioms Unification.RegistrationCore.rankFraction_ge
#print axioms Unification.RegistrationCore.HorizonPencil.CrossSection.rescale_σ
#print axioms Unification.RegistrationCore.HorizonPencil.CrossSection.rescale_gained
#print axioms Unification.RegistrationCore.HorizonPencil.LostRegistrars.bits_smul
#print axioms Unification.RegistrationCore.HorizonPencil.HorizonCut.merged_eq
#print axioms Unification.RegistrationCore.HorizonPencil.HorizonCut.entropyGain_eq
#print axioms Unification.RegistrationCore.HorizonPencil.HorizonCut.split_clausius
#print axioms Unification.RegistrationCore.HorizonPencil.HorizonCut.heat_ge_merging
#print axioms Unification.RegistrationCore.HorizonPencil.HorizonCut.heat_ge_flux
#print axioms Unification.RegistrationCore.HorizonPencil.HorizonCut.gained_of_saturated
#print axioms Unification.RegistrationCore.HorizonPencil.HorizonCut.bits_sub_gained
#print axioms Unification.RegistrationCore.HorizonPencil.HorizonCut.balance_fails_of_saturated
#print axioms Unification.RegistrationCore.HorizonPencil.HorizonCut.balance_rescaled
#print axioms Unification.RegistrationCore.HorizonPencil.HorizonCut.no_balance_of_varying
#print axioms Unification.RegistrationCore.HorizonPencil.HorizonCut.balance_at_iff_deficit
#print axioms Unification.RegistrationCore.HorizonPencil.newtonG_merging
#print axioms Unification.RegistrationCore.HorizonPencil.HorizonCut.bits_eq_zero_of_log_nat
#print axioms Unification.RegistrationCore.HorizonPencil.nine_fourths_of_area
#print axioms Unification.RegistrationCore.HorizonPencil.histories_of_registrations
#print axioms Unification.RegistrationCore.HorizonPencil.not_area_law_of_exponent
#print axioms Unification.RegistrationCore.HorizonPencil.not_area_law_of_log
#print axioms Unification.RegistrationCore.HorizonPencil.power_law_vanish
#print axioms Unification.RegistrationCore.HorizonPencil.log_law_vanish
#print axioms Unification.RegistrationCore.shannonEntropy_eq_log_card_iff
#print axioms Unification.RegistrationCore.HorizonRecord.ofStates_saturated_iff
#print axioms Unification.RegistrationCore.push_prob_eq_zero_of_not_written
#print axioms Unification.RegistrationCore.mergeRecord_support_one
#print axioms Unification.RegistrationCore.mergeRecord_saturated_one_iff
#print axioms Unification.RegistrationCore.mergeRecord_saturated_of_uniform
#print axioms Unification.RegistrationCore.unequalReadout_registrations
#print axioms Unification.RegistrationCore.unequalReadout_entropy
#print axioms Unification.RegistrationCore.unequalReadout_entropy_lt
#print axioms Unification.RegistrationCore.unequal_classes_unsaturated
#print axioms Unification.RegistrationCore.HorizonPencil.WitnessData.mh₀_nonneg
#print axioms Unification.RegistrationCore.HorizonPencil.WitnessData.ma_nonneg
#print axioms Unification.RegistrationCore.HorizonPencil.WitnessData.mb_nonneg
#print axioms Unification.RegistrationCore.HorizonPencil.WitnessData.mμ₀_entropy
#print axioms Unification.RegistrationCore.HorizonPencil.WitnessData.mpush_entropy
#print axioms Unification.RegistrationCore.HorizonPencil.WitnessData.mν_entropy
#print axioms Unification.RegistrationCore.HorizonPencil.WitnessData.m_hc₁
#print axioms Unification.RegistrationCore.HorizonPencil.WitnessData.mcut_mergingLaw
#print axioms Unification.RegistrationCore.HorizonPencil.WitnessData.mcut_saturatedStart
#print axioms Unification.RegistrationCore.HorizonPencil.WitnessData.mcut_deficitStop
#print axioms Unification.RegistrationCore.HorizonPencil.WitnessData.mcut_saturated
#print axioms Unification.RegistrationCore.HorizonPencil.WitnessData.mcut_balance
#print axioms Unification.RegistrationCore.HorizonPencil.exists_null
#print axioms Unification.RegistrationCore.HorizonPencil.merging_inhabited
