import DimensionalUnification.Hangs.Settings
import DimensionalUnification.Hangs.PartlyLocked
import DimensionalUnification.Hangs.CouplingIsEnergy
import DimensionalUnification.Hangs.Jammed

/-!
# One setting for gravity: phase room per area (`η`)

`Settings.lean` notes a gap in the thesis: `η` (horizon phase room per unit area in `Jammed`), the
coupling-to-energy scale of `CouplingIsEnergy`, and the thermal common-mode scale `c` of `Favoured`
and `PartlyLocked` each stand for the strength of gravity, yet were written as separate parameters.

This file joins them under one setting `η`, given fixed quantum/reference scales `(ħ, m, r, kT, τ)`:

* `G = 1 / (4 ħ η)` (matching `S6.newtonG`, `Jammed`).
* `alpha = Settings.strength ħ G m` (`= G m² / ħ`, setting the Chandrasekhar ceiling `α^(-3/2)`).
* `gammaSq = G τ / (2 ħ r)` (setting the squared coupling-to-energy scale in `CouplingIsEnergy`).
* `cSq = G m² / (r kT)` (setting the squared thermal common-mode scale in `Favoured` / `PartlyLocked`).

Results:

* `meanField_bounded`: on `[0, 1]`, the quadratic mean-field gain `cSq * p² / 2` has Lipschitz
  slope at most `cSq`.
* `partly_locked_of_setting`: for any positive `η` and any entropy cost `s` per locked mode, a
  favoured locking fraction `p` exists and stays strictly partial (`0 < p < 1`) and bounded above
  by `exp (1 + cSq - s)`.
* `rescale_eta`: scaling `η ↦ lam * η` (`lam > 0`) scales `G`, `alpha`, `gammaSq`, and `cSq`
  simultaneously by `lam⁻¹`, and scales the stability ceiling `α^(-3/2)` by `lam^(3/2)`.
* `more_room_weakens_all`: increasing phase room `η` strictly weakens `G`, `alpha`, `gammaSq`,
  `cSq`, and the `PartlyLocked` upper bound `exp (1 + cSq - s)`, while strictly raising the maximum
  body count `α^(-3/2)` that can stand.
* `coupling_phase_from_setting`: when the additive coupling strength equals `√gammaSq · log n`,
  the joint geometric phase between levels `a` and `b` in `CouplingIsEnergy` equals
  `-(4 * gammaSq) * log a * log b`, which scales directly as `η⁻¹`.

**What is taken.** The dimensional identifications tying `G` to `1 / (4 ħ η)`, `cSq` to
`G m² / (r kT)`, and `gammaSq` to `G τ / (2 ħ r)` (at fixed `ħ, m, r, kT, τ`, `c = 1`), plus the
bounded-slope mean-field gain `cSq * p² / 2`.

**What is not shown.** What selects the numerical value of `η` in our universe. Deriving `r` or
`τ` from an emergent spacetime metric rather than treating them as fixed reference scales.
-/

namespace DimensionalUnification.Hangs.OneSetting

open Real Set
open DimensionalUnification.S6 DimensionalUnification.Hangs.Settings
open DimensionalUnification.Hangs.PartlyLocked DimensionalUnification.CouplingIsEnergy

noncomputable section

/-- One horizon phase-room setting `η` together with fixed quantum and reference scales. -/
structure GravitySetting where
  (η ħ m r kT τ : ℝ)
  η_pos : 0 < η
  ħ_pos : 0 < ħ
  m_pos : 0 < m
  r_pos : 0 < r
  kT_pos : 0 < kT
  τ_pos : 0 < τ

namespace GravitySetting

variable (S : GravitySetting)

/-- Newton's constant from horizon phase room per unit area (`Jammed` / `S6.newtonG`). -/
def G : ℝ := newtonG S.ħ S.η

theorem G_eq : S.G = 1 / (4 * S.ħ * S.η) := rfl

theorem G_pos : 0 < S.G := by
  have := S.ħ_pos; have := S.η_pos
  unfold G newtonG
  positivity

/-- Dimensionless gravitational strength `α = G m² / ħ` (`Settings.strength`, `c = 1`). -/
def alpha : ℝ := strength S.ħ S.G S.m

theorem alpha_pos : 0 < S.alpha := by
  have := S.ħ_pos; have := S.G_pos; have := S.m_pos
  unfold alpha strength
  positivity

/-- Squared coupling-to-energy scale `gammaSq = G τ / (2 ħ r)` for `CouplingIsEnergy`. -/
def gammaSq : ℝ := S.G * S.τ / (2 * S.ħ * S.r)

theorem gammaSq_pos : 0 < S.gammaSq := by
  have := S.G_pos; have := S.τ_pos; have := S.ħ_pos; have := S.r_pos
  unfold gammaSq
  positivity

/-- Squared thermal common-mode scale `cSq = G m² / (r kT)` for `Favoured` / `PartlyLocked`. -/
def cSq : ℝ := S.G * S.m ^ 2 / (S.r * S.kT)

theorem cSq_pos : 0 < S.cSq := by
  have := S.G_pos; have := S.m_pos; have := S.r_pos; have := S.kT_pos
  unfold cSq
  positivity

/-- Rescale horizon phase room per unit area by `lam > 0`, holding reference scales fixed. -/
def rescale (lam : ℝ) (hlam : 0 < lam) : GravitySetting :=
  { S with η := lam * S.η, η_pos := mul_pos hlam S.η_pos }

end GravitySetting

/-- Quadratic mean-field locking gain `cSq * p² / 2` corresponding to `Favoured.weight_eq`. -/
def meanFieldGain (cSq p : ℝ) : ℝ := cSq * p ^ 2 / 2

/-- **Bounded slope of the mean-field locking gain on `[0, 1]`.** -/
theorem meanField_bounded {cSq : ℝ} (hc : 0 ≤ cSq) : Bounded (meanFieldGain cSq) cSq := by
  intro p hp q hq
  have hsum : |p + q| ≤ 2 := by
    rw [abs_of_nonneg (by linarith [hp.1, hq.1])]
    linarith [hp.2, hq.2]
  have hdiff : |meanFieldGain cSq p - meanFieldGain cSq q| =
      (cSq / 2) * |p + q| * |p - q| := by
    have hfac : meanFieldGain cSq p - meanFieldGain cSq q = (cSq / 2) * (p + q) * (p - q) := by
      unfold meanFieldGain; ring
    rw [hfac, abs_mul, abs_mul, abs_of_nonneg (by linarith)]
  rw [hdiff]
  have hle : (cSq / 2) * |p + q| ≤ cSq := by nlinarith
  exact mul_le_mul_of_nonneg_right hle (abs_nonneg _)

/-- **A positive setting always favours a strictly partial common-mode lock.** -/
theorem partly_locked_of_setting (S : GravitySetting) (s : ℝ) :
    ∃ p, Best (meanFieldGain S.cSq) s p ∧ 0 < p ∧ p < 1 ∧ p ≤ exp (1 + S.cSq - s) := by
  have hb := meanField_bounded S.cSq_pos.le
  obtain ⟨p, hp⟩ := exists_favoured hb s
  obtain ⟨hp0, hp1⟩ := favoured_partly hb hp
  exact ⟨p, hp, hp0, hp1, favoured_weak hb hp⟩

/-- **Exact co-scaling under `η ↦ lam * η`.** Multiplying horizon phase room by `lam > 0` scales
`G`, `alpha`, `gammaSq`, and `cSq` together by `lam⁻¹`, and scales the stability ceiling
`α^(-3/2)` by `lam^(3/2)`. -/
theorem rescale_eta (S : GravitySetting) {lam : ℝ} (hlam : 0 < lam) :
    (S.rescale lam hlam).G = lam⁻¹ * S.G ∧
    (S.rescale lam hlam).alpha = lam⁻¹ * S.alpha ∧
    (S.rescale lam hlam).gammaSq = lam⁻¹ * S.gammaSq ∧
    (S.rescale lam hlam).cSq = lam⁻¹ * S.cSq ∧
    (S.rescale lam hlam).alpha ^ (-(3 / 2) : ℝ) = lam ^ (3 / 2 : ℝ) * S.alpha ^ (-(3 / 2) : ℝ) := by
  have hG : (S.rescale lam hlam).G = lam⁻¹ * S.G := by
    simp only [GravitySetting.G, GravitySetting.rescale, newtonG]
    field_simp [hlam.ne', S.ħ_pos.ne', S.η_pos.ne']
  have hα : (S.rescale lam hlam).alpha = lam⁻¹ * S.alpha := by
    simp only [GravitySetting.alpha, strength, hG]
    change lam⁻¹ * S.G * S.m ^ 2 / S.ħ = lam⁻¹ * (S.G * S.m ^ 2 / S.ħ)
    ring
  have hγ : (S.rescale lam hlam).gammaSq = lam⁻¹ * S.gammaSq := by
    simp only [GravitySetting.gammaSq, hG]
    change lam⁻¹ * S.G * S.τ / (2 * S.ħ * S.r) = lam⁻¹ * (S.G * S.τ / (2 * S.ħ * S.r))
    ring
  have hc : (S.rescale lam hlam).cSq = lam⁻¹ * S.cSq := by
    simp only [GravitySetting.cSq, hG]
    change lam⁻¹ * S.G * S.m ^ 2 / (S.r * S.kT) = lam⁻¹ * (S.G * S.m ^ 2 / (S.r * S.kT))
    ring
  have hceil : (S.rescale lam hlam).alpha ^ (-(3 / 2) : ℝ) =
      lam ^ (3 / 2 : ℝ) * S.alpha ^ (-(3 / 2) : ℝ) := by
    rw [hα, mul_rpow (inv_nonneg.mpr hlam.le) S.alpha_pos.le, inv_rpow hlam.le, rpow_neg hlam.le,
      inv_inv]
  exact ⟨hG, hα, hγ, hc, hceil⟩

/-- **More horizon phase room weakens every coupling together.** Given identical reference scales
`(ħ, m, r, kT, τ)` and `S₁.η < S₂.η`, all four gravitational couplings and the `PartlyLocked`
upper bound strictly decrease while the Chandrasekhar-scale body ceiling strictly increases. -/
theorem more_room_weakens_all (S₁ S₂ : GravitySetting)
    (hħ : S₁.ħ = S₂.ħ) (hm : S₁.m = S₂.m) (hr : S₁.r = S₂.r)
    (hkT : S₁.kT = S₂.kT) (hτ : S₁.τ = S₂.τ) (hη : S₁.η < S₂.η) (s : ℝ) :
    S₂.G < S₁.G ∧
    S₂.alpha < S₁.alpha ∧
    S₂.gammaSq < S₁.gammaSq ∧
    S₂.cSq < S₁.cSq ∧
    exp (1 + S₂.cSq - s) < exp (1 + S₁.cSq - s) ∧
    S₁.alpha ^ (-(3 / 2) : ℝ) < S₂.alpha ^ (-(3 / 2) : ℝ) := by
  have hG : S₂.G < S₁.G := by
    unfold GravitySetting.G newtonG
    rw [← hħ]
    exact one_div_lt_one_div_of_lt (mul_pos (mul_pos (by norm_num) S₁.ħ_pos) S₁.η_pos)
      (mul_lt_mul_of_pos_left hη (mul_pos (by norm_num) S₁.ħ_pos))
  have hα : S₂.alpha < S₁.alpha := by
    unfold GravitySetting.alpha strength
    rw [← hħ, ← hm]
    have hnum : S₂.G * S₁.m ^ 2 < S₁.G * S₁.m ^ 2 :=
      mul_lt_mul_of_pos_right hG (sq_pos_of_pos S₁.m_pos)
    exact div_lt_div_of_pos_right hnum S₁.ħ_pos
  have hγ : S₂.gammaSq < S₁.gammaSq := by
    unfold GravitySetting.gammaSq
    rw [← hħ, ← hr, ← hτ]
    have hnum : S₂.G * S₁.τ < S₁.G * S₁.τ := mul_lt_mul_of_pos_right hG S₁.τ_pos
    exact div_lt_div_of_pos_right hnum (mul_pos (mul_pos (by norm_num) S₁.ħ_pos) S₁.r_pos)
  have hc : S₂.cSq < S₁.cSq := by
    unfold GravitySetting.cSq
    rw [← hm, ← hr, ← hkT]
    have hnum : S₂.G * S₁.m ^ 2 < S₁.G * S₁.m ^ 2 :=
      mul_lt_mul_of_pos_right hG (sq_pos_of_pos S₁.m_pos)
    exact div_lt_div_of_pos_right hnum (mul_pos S₁.r_pos S₁.kT_pos)
  have hexp : exp (1 + S₂.cSq - s) < exp (1 + S₁.cSq - s) :=
    exp_lt_exp.mpr (by linarith)
  have hceil : S₁.alpha ^ (-(3 / 2) : ℝ) < S₂.alpha ^ (-(3 / 2) : ℝ) :=
    rpow_lt_rpow_of_neg S₂.alpha_pos hα (by norm_num)
  exact ⟨hG, hα, hγ, hc, hexp, hceil⟩

/-- **Joint geometric phase from the one setting `η`.** When the additive coupling strength of
`CouplingIsEnergy` carries scale `√S.gammaSq`, the joint phase between levels `a` and `b` equals
`-(4 * S.gammaSq) * log a * log b` (inversely proportional to `S.η`). -/
theorem coupling_phase_from_setting (S : GravitySetting) {f : ℕ → ℝ}
    (hscale : ∀ n, n ≠ 0 → f n = √S.gammaSq * log n) {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    phase f 1 (a * b) - phase f 1 a - phase f 1 b = -(4 * S.gammaSq) * log a * log b := by
  have hab : a * b ≠ 0 := mul_ne_zero ha hb
  have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr (Nat.pos_of_ne_zero ha)
  have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hb)
  unfold phase
  rw [hscale (a * b) hab, hscale a ha, hscale b hb, Nat.cast_mul, log_mul ha_pos.ne' hb_pos.ne',
    norm_one]
  have hsq : √S.gammaSq ^ 2 = S.gammaSq := sq_sqrt S.gammaSq_pos.le
  simp only [mul_pow, hsq]
  ring

end

end DimensionalUnification.Hangs.OneSetting

#print axioms DimensionalUnification.Hangs.OneSetting.meanField_bounded
#print axioms DimensionalUnification.Hangs.OneSetting.partly_locked_of_setting
#print axioms DimensionalUnification.Hangs.OneSetting.rescale_eta
#print axioms DimensionalUnification.Hangs.OneSetting.more_room_weakens_all
#print axioms DimensionalUnification.Hangs.OneSetting.coupling_phase_from_setting
