import DimensionalUnification.Hangs.ModeSaturation
import DimensionalUnification.Hangs.Jammed
import DimensionalUnification.Hangs.OneSetting

/-!
# Mode saturation joined to horizon jamming

`Jammed.lean` notes a seam: Einstein's equation follows from a horizon whose phase room per unit
area is `η`, while `ModeSaturation.lean` shows that any finite group `s` of prime modes saturates
below `modeRoom s = ∑ p ∈ s, log p / (p - 1)` and sends all excess energy out into the rest of the
whole.

This file joins them directly:

* `modeRoom_pos`, `modeRoom_strictMono`: adding more modes strictly expands the saturation ceiling.
* `pinned_modes_strictly_below_room`: for every `β > 1`, the energy held in a nonempty finite group
  `s` stays strictly below `modeRoom s`.
* `overflow_into_bulk`: near `β = 1⁺`, every excess `M` above `modeRoom s` is carried by prime
  modes strictly disjoint from `s`.
* `saturation_meets_jammed_einstein`: taking horizon phase room `a ↦ modeRoom s * a` in
  `Jammed.einstein_of_matched` yields Einstein's equation with `G = newtonG ħ (modeRoom s)`.
* `more_pinned_modes_weaker_G`: adding pinned modes to a horizon strictly weakens `G`, `alpha`,
  `gammaSq`, `cSq`, and the `PartlyLocked` upper bound, while raising the Chandrasekhar-scale body
  ceiling `α^(-3/2)` (`OneSetting.more_room_weakens_all`).

**What is taken.** That a horizon's phase room per unit area equals the saturation ceiling
`modeRoom s` of a nonempty finite group of prime modes (times area `a`), alongside all premises of
`Jammed.einstein_of_matched` and `OneSetting.GravitySetting`.

**What is not shown.** Which finite group `s` of prime modes constitutes a horizon, or why room
scales linearly with area rather than another function of `s`.
-/

namespace DimensionalUnification.Hangs.SaturationHorizon

open Filter Topology
open DimensionalUnification.S6 DimensionalUnification.Geometry DimensionalUnification.Geometry.Spacetime
open DimensionalUnification.Hangs.ModeSaturation DimensionalUnification.Hangs.OneSetting

noncomputable section

/-- Total saturation ceiling of a finite group `s` of prime modes (`∑ p ∈ s, log p / (p - 1)`). -/
def modeRoom (s : Finset Nat.Primes) : ℝ := ∑ p ∈ s, maxModeEnergy p

/-- Linear area-room homomorphism `a ↦ modeRoom s * a` matching `Jammed.einstein_of_matched`. -/
def modeRoomHom (s : Finset Nat.Primes) : ℝ →+ ℝ := AddMonoidHom.mulLeft (modeRoom s)

theorem modeRoom_pos {s : Finset Nat.Primes} (hs : s.Nonempty) : 0 < modeRoom s :=
  Finset.sum_pos (fun p _ => maxModeEnergy_pos p) hs

theorem modeRoom_strictMono {s₁ s₂ : Finset Nat.Primes} (h : s₁ ⊂ s₂) :
    modeRoom s₁ < modeRoom s₂ := by
  obtain ⟨p, hp2, hp1⟩ := Finset.exists_of_ssubset h
  exact Finset.sum_lt_sum_of_subset h.subset hp2 hp1 (maxModeEnergy_pos p)
    fun q _ _ => (maxModeEnergy_pos q).le

/-- **Pinned modes stay strictly below their ceiling.** For every `β > 1`, a nonempty finite set
`s` carries strictly less energy than `modeRoom s`. -/
theorem pinned_modes_strictly_below_room {s : Finset Nat.Primes} (hs : s.Nonempty)
    {β : ℝ} (hβ : 1 < β) : ∑ p ∈ s, modeEnergy p β < modeRoom s :=
  Finset.sum_lt_sum_of_nonempty hs fun p _ => modeEnergy_lt p hβ

/-- **Excess energy overflows into unread bulk modes.** Near the fold (`β → 1⁺`), any bound `M`
is surpassed by modes strictly disjoint from `s`. -/
theorem overflow_into_bulk (s : Finset Nat.Primes) (M : ℝ) :
    ∃ t : Finset Nat.Primes, Disjoint s t ∧
      ∀ᶠ β in 𝓝[>] (1 : ℝ), M < ∑ p ∈ t, modeEnergy p β := by
  classical
  obtain ⟨t', ht'⟩ := passes_every_bound (M + modeRoom s)
  refine ⟨t' \ s, Finset.disjoint_sdiff, ?_⟩
  filter_upwards [ht', self_mem_nhdsWithin] with β hβ h1
  have h1 : 1 < β := h1
  have hs : ∑ p ∈ s, modeEnergy p β ≤ modeRoom s :=
    Finset.sum_le_sum fun p _ => (modeEnergy_lt p h1).le
  have hsplit : ∑ p ∈ t', modeEnergy p β ≤
      ∑ p ∈ t' \ s, modeEnergy p β + ∑ p ∈ s, modeEnergy p β := by
    rw [← Finset.sum_union Finset.sdiff_disjoint]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (by intro p hp; by_cases h : p ∈ s <;> simp [hp, h])
      fun p _ _ => (modeEnergy_pos p h1).le
  linarith

/-- **Saturation ceiling feeds `Jammed.einstein_of_matched` directly.** Taking horizon phase room
as `a ↦ modeRoom s * a` yields Einstein's equation with `G = newtonG K.ħ (modeRoom s)`. -/
theorem saturation_meets_jammed_einstein {d : ℕ} (S : Spacetime d) (K : Scales d) (hd : 3 ≤ d)
    {s : Finset Nat.Primes} (hs : s.Nonempty)
    (area load : Vec d → Vec d → ℝ → ℝ)
    (focus : ∀ p k, IsNull k → HasDerivAt (area p k) (S.deltaA K.c p k) 0)
    (crosses : ∀ p k, IsNull k → HasDerivAt (load p k) (S.phaseAcross K p k) 0)
    (matched : ∀ p k, IsNull k → ∀ᶠ u in 𝓝 0, load p k u = modeRoomHom s (area p k u)) :
    ∃ Λ : ℝ, ∀ a b, einsteinTensor S.metric a b + C Λ * S.metric.g a b =
      C (8 * Real.pi * newtonG K.ħ (modeRoom s)) * S.T a b := by
  have hmore : ∀ a, 0 < a → 0 < modeRoomHom s a := fun a ha =>
    mul_pos (modeRoom_pos hs) ha
  have h1 : modeRoomHom s 1 = modeRoom s := mul_one (modeRoom s)
  simpa only [h1] using S.einstein_of_matched K hd (modeRoomHom s) hmore area load focus crosses matched

/-- **More pinned modes strictly weaken all couplings together.** Expanding `s₁ ⊂ s₂` strictly
lowers `G`, `alpha`, `gammaSq`, `cSq`, and the `PartlyLocked` upper bound, while strictly raising
the Chandrasekhar-scale body ceiling `α^(-3/2)`. -/
theorem more_pinned_modes_weaker_G {s₁ s₂ : Finset Nat.Primes}
    (hs₁ : s₁.Nonempty) (hsub : s₁ ⊂ s₂)
    {ħ m r kT τ : ℝ} (hħ : 0 < ħ) (hm : 0 < m) (hr : 0 < r) (hkT : 0 < kT) (hτ : 0 < τ) (s : ℝ) :
    let S₁ : GravitySetting := ⟨modeRoom s₁, ħ, m, r, kT, τ, modeRoom_pos hs₁, hħ, hm, hr, hkT, hτ⟩
    let S₂ : GravitySetting := ⟨modeRoom s₂, ħ, m, r, kT, τ, modeRoom_pos (hs₁.mono hsub.subset), hħ, hm, hr, hkT, hτ⟩
    newtonG ħ (modeRoom s₂) < newtonG ħ (modeRoom s₁) ∧
    S₂.alpha < S₁.alpha ∧
    S₂.gammaSq < S₁.gammaSq ∧
    S₂.cSq < S₁.cSq ∧
    Real.exp (1 + S₂.cSq - s) < Real.exp (1 + S₁.cSq - s) ∧
    S₁.alpha ^ (-(3 / 2) : ℝ) < S₂.alpha ^ (-(3 / 2) : ℝ) := by
  let S₁ : GravitySetting := ⟨modeRoom s₁, ħ, m, r, kT, τ, modeRoom_pos hs₁, hħ, hm, hr, hkT, hτ⟩
  let S₂ : GravitySetting := ⟨modeRoom s₂, ħ, m, r, kT, τ, modeRoom_pos (hs₁.mono hsub.subset), hħ, hm, hr, hkT, hτ⟩
  exact more_room_weakens_all S₁ S₂ rfl rfl rfl rfl rfl (modeRoom_strictMono hsub) s

end

end DimensionalUnification.Hangs.SaturationHorizon

#print axioms DimensionalUnification.Hangs.SaturationHorizon.modeRoom_pos
#print axioms DimensionalUnification.Hangs.SaturationHorizon.modeRoom_strictMono
#print axioms DimensionalUnification.Hangs.SaturationHorizon.pinned_modes_strictly_below_room
#print axioms DimensionalUnification.Hangs.SaturationHorizon.overflow_into_bulk
#print axioms DimensionalUnification.Hangs.SaturationHorizon.saturation_meets_jammed_einstein
#print axioms DimensionalUnification.Hangs.SaturationHorizon.more_pinned_modes_weaker_G
