import Unification.RegistrationHeat.Saturation

/-!
# A real-weighted matter count

`LostRegistrars` counts the registrations lost across a null pencil over a whole number of emitters.
If each emitter's lost count scales as `|t|` under `k ↦ t k`, a whole number of them cannot carry
the area law on the null cone (`covariant_whole_crossings_vanish`). A weight on each emitter can.

**A weight needs no structure of its own.** An emitter of weight `w > 0` is an emitter with `ħ/w` in
place of `ħ` (`Emitter.scale_lost`, `Emitter.scale_lostHeat`). So a family with weights `≥ 0` is a
family (`EmitterFamily.weigh`), with the weighted count (`weigh_elapsed`), the weighted lost heat
(`weigh_lostHeat`), and the same `k_B`, temperature and reversibility (`weigh_ledger`). All that is
proved of `LostRegistrars` and the balance holds for weighted counts as it stands.

* `weight_density_law`: if the bits are `W k · b k` with `b (t k) = |t| b k`, and the area law holds,
  then `W (t k) = |t| W k`.

**NOT SHOWN.** That a weight that is not a whole number counts the registrations of a finite cut.
-/

namespace Unification.RegistrationCore.HorizonPencil

open Real TickCount Horizon Jacobson Matrix

/-! ## A weight is a registration rate: one emitter with `ħ / w` -/

/-- A ledger whose count and heat are multiplied by `w > 0`, with `ħ / w` in place of `ħ`. -/
noncomputable def scaleLedger (E : RegistrationHeat ℝ) {w : ℝ} (hw : 0 < w) :
    RegistrationHeat ℝ where
  count := ⟨fun τ => w * E.count.count τ, fun _ _ h => mul_le_mul_of_nonneg_left (E.count.mono h) hw.le⟩
  kB := E.kB
  kB_pos := E.kB_pos
  T := E.T
  T_pos := E.T_pos
  ħ := E.ħ / w
  ħ_pos := div_pos E.ħ_pos hw
  heat τ := w * E.heat τ
  clausius p q h := by
    have h1 := mul_le_mul_of_nonneg_left (E.clausius p q h) hw.le
    simp only [TickCount.elapsed] at h1 ⊢
    nlinarith [h1]
  paid_only_registered p q h h0 := by
    simp only [TickCount.elapsed] at h0
    have hc : E.count.elapsed p q = 0 := by
      simp only [TickCount.elapsed]
      have : w * (E.count.count q - E.count.count p) = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_left hw.ne'
    have := E.paid_only_registered p q h hc
    rw [← mul_sub, this, mul_zero]

/-- An emitter whose ledger is scaled by `w > 0` (`scaleLedger`). It still ticks once per thermal
tick of its own ledger, which is `1 / w` of the original's. -/
noncomputable def Emitter.scale (E : Emitter) {w : ℝ} (hw : 0 < w) : Emitter where
  ledger := scaleLedger E.ledger hw
  at_thermal_tick τ := by
    change w * E.ledger.count.count τ = τ / ((E.ledger.ħ / w) / (E.ledger.kB * E.ledger.T))
    rw [E.at_thermal_tick τ]
    unfold RegistrationHeat.thermalTick
    have := E.ledger.ħ_pos.ne'; have := E.ledger.kB_pos.ne'; have := E.ledger.T_pos.ne'
    have := hw.ne'
    field_simp
  cross := E.cross

/-- **THEOREM**. The scaled emitter's `ħ` is the original's divided by `w`. -/
theorem Emitter.scale_ħ (E : Emitter) {w : ℝ} (hw : 0 < w) :
    (E.scale hw).ledger.ħ = E.ledger.ħ / w := rfl

/-- **THEOREM** (a weight is `ħ / w`). The lost count of the emitter with `ħ / w` is `w` times the
original's lost count, at every reading. -/
theorem Emitter.scale_lost (E : Emitter) {w : ℝ} (hw : 0 < w) (τ : ℝ) :
    (E.scale hw).lost.count τ = w * E.lost.count τ := by
  simp only [Emitter.lost, lostCount]
  change (τ - min τ E.cross) / ((E.ledger.ħ / w) / (E.ledger.kB * E.ledger.T)) =
    w * ((τ - min τ E.cross) / (E.ledger.ħ / (E.ledger.kB * E.ledger.T)))
  have := E.ledger.ħ_pos.ne'; have := E.ledger.kB_pos.ne'; have := E.ledger.T_pos.ne'
  have := hw.ne'
  field_simp

/-- **THEOREM**. The heat it exports for them is `w` times the original's. -/
theorem Emitter.scale_lostHeat (E : Emitter) {w : ℝ} (hw : 0 < w) (τ : ℝ) :
    (E.scale hw).lostHeat.heat τ = w * E.lostHeat.heat τ := by
  change w * E.ledger.heat _ - w * E.ledger.heat _ = w * (E.ledger.heat _ - E.ledger.heat _)
  exact (mul_sub ..).symm

/-! ## A family with weights is a family -/

namespace EmitterFamily

variable {ι : Type*} (F : EmitterFamily ι) (w : ι → ℝ)

/-- The family in which each emitter `i` of `F` has the weight `w i`. Those of weight `0` are left
out. -/
noncomputable def weigh : EmitterFamily ι := open Classical in
  { F with
    emitters := F.emitters.filter fun i => 0 < w i
    emitter := fun i => if h : 0 < w i then (F.emitter i).scale h else F.emitter i }

variable {w}

theorem weigh_sum (hw : ∀ i ∈ F.emitters, 0 ≤ w i) (g f : ι → ℝ)
    (h : ∀ i, 0 < w i → g i = w i * f i) :
    ∑ i ∈ (F.weigh w).emitters, g i = ∑ i ∈ F.emitters, w i * f i := by
  classical
  change ∑ i ∈ F.emitters.filter _, g i = _
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun i hi => ?_
  split_ifs with h0
  · exact h i h0
  · rw [le_antisymm (not_lt.1 h0) (hw i hi), zero_mul]

/-- **THEOREM**. Its count is `Σ w i ×` (the lost count of `i`). -/
theorem weigh_elapsed (hw : ∀ i ∈ F.emitters, 0 ≤ w i) (p q : ℝ) :
    (F.weigh w).pencilCount.elapsed p q =
      ∑ i ∈ F.emitters, w i * (F.emitter i).lost.elapsed (F.clock i p) (F.clock i q) := by
  rw [pencilCount_elapsed]
  refine F.weigh_sum hw _ _ fun i h => ?_
  simp only [weigh, h, dite_true, TickCount.elapsed, Emitter.scale_lost, mul_sub]

/-- **THEOREM**. Its lost heat is `Σ w i ×` (the lost heat of `i`). -/
theorem weigh_lostHeat (hw : ∀ i ∈ F.emitters, 0 ≤ w i) (s : ℝ) :
    (F.weigh w).lostHeat s = ∑ i ∈ F.emitters, w i * (F.emitter i).lostHeat.heat (F.clock i s) := by
  refine F.weigh_sum hw _ _ fun i h => ?_
  simp only [weigh, h, dite_true, Emitter.scale_lostHeat]

/-- **THEOREM**. Its emitters have the `k_B` and the temperature of the originals, and are reversible
if they are. -/
theorem weigh_ledger (i : ι) : ((F.weigh w).emitter i).ledger.kB = (F.emitter i).ledger.kB ∧
    ((F.weigh w).emitter i).ledger.T = (F.emitter i).ledger.T ∧
    ((F.emitter i).ledger.Reversible → ((F.weigh w).emitter i).ledger.Reversible) := by
  by_cases h : 0 < w i
  · rw [show (F.weigh w).emitter i = (F.emitter i).scale h from dif_pos h]
    refine ⟨rfl, rfl, fun hR p q hpq => ?_⟩
    have := hR p q hpq
    simp only [Emitter.scale, scaleLedger, RegistrationHeat.entropy, TickCount.elapsed] at this ⊢
    rw [← mul_sub, this]; ring
  · rw [show (F.weigh w).emitter i = F.emitter i from dif_neg h]
    exact ⟨rfl, rfl, id⟩

end EmitterFamily

/-! ## The density law -/

variable {d : ℕ}

/-- **THEOREM** (the density law). Suppose on every null generator the bits are a total weight
`W k` times a per-emitter lost count `b k > 0`, the per-emitter count is covariant along rays,
`b (t k) = |t| b k`, and the area law `ln 2 · bits = η δA` holds on every null generator. Then
`W (t k) = |t| W k` for every null `k` and `t ≠ 0`: the number of crossings per pencil scales
as the normalisation of the generator. -/
theorem weight_density_law (H : HorizonGeometry d) (W b : (Fin d → ℝ) → ℝ)
    (hb : ∀ k, IsNull k → 0 < b k)
    (hcov : ∀ k, IsNull k → ∀ t : ℝ, t ≠ 0 → b (t • k) = |t| * b k)
    (area : ∀ k, IsNull k → Real.log 2 * (W k * b k) = H.η * H.deltaA k)
    {k : Fin d → ℝ} (hk : IsNull k) {t : ℝ} (ht : t ≠ 0) : W (t • k) = |t| * W k := by
  obtain ⟨htk, sc⟩ := deltaA_smul H hk ht
  have e1 := area _ htk
  rw [sc, hcov k hk t ht] at e1
  have e2 := area k hk
  have hl := Real.log_pos one_lt_two
  have hbk := hb k hk
  have hat : 0 < |t| := abs_pos.2 ht
  have : Real.log 2 * b k * |t| * W (t • k) = Real.log 2 * b k * |t| * (|t| * W k) := by
    have h3 : H.η * (t ^ 2 * H.deltaA k) = |t| ^ 2 * (H.η * H.deltaA k) := by
      rw [sq_abs]; ring
    rw [h3, ← e2] at e1
    linarith
  exact mul_left_cancel₀ (mul_pos (mul_pos hl hbk) hat).ne' this

/-- **THEOREM** (the weight is fixed). Under the area law, `W k = η δA(k) / (ln 2 · b k)`. -/
theorem weight_eq_of_area (H : HorizonGeometry d) {W b : (Fin d → ℝ) → ℝ} {k : Fin d → ℝ}
    (hb : 0 < b k) (area : Real.log 2 * (W k * b k) = H.η * H.deltaA k) :
    W k = H.η * H.deltaA k / (Real.log 2 * b k) := by
  have hl := Real.log_pos one_lt_two
  rw [eq_div_iff (mul_pos hl hb).ne', ← area]; ring

end Unification.RegistrationCore.HorizonPencil

#print axioms Unification.RegistrationCore.HorizonPencil.Emitter.scale_ħ
#print axioms Unification.RegistrationCore.HorizonPencil.Emitter.scale_lost
#print axioms Unification.RegistrationCore.HorizonPencil.Emitter.scale_lostHeat
#print axioms Unification.RegistrationCore.HorizonPencil.EmitterFamily.weigh_elapsed
#print axioms Unification.RegistrationCore.HorizonPencil.EmitterFamily.weigh_lostHeat
#print axioms Unification.RegistrationCore.HorizonPencil.EmitterFamily.weigh_ledger
#print axioms Unification.RegistrationCore.HorizonPencil.weight_density_law
#print axioms Unification.RegistrationCore.HorizonPencil.weight_eq_of_area
