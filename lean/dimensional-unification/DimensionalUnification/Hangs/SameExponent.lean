import Mathlib

/-!
# Turbulence's 9/4 and the record's 9/4: where they meet, and what is put in

Premise 43 (author, 23 December 2026): "Irreversible 9/4 = time/energy. Reversible 9/4 = geometry." This file asks whether one premise gives both
the turbulent `Re ^ (9/4)` and the record's `n ^ (9/4)` (`CancellationMeet.recordVolumeExp` in `lean/mathlib`), with no `9/4` put in.

**Turbulence, for any order.** Let the flux through scale `ℓ` be `u_ℓ ^ m / ℓ`, the same at every scale: `m = 3` for Navier and Stokes, where
the quadratic term moves energy through triads. Other `m` are this file's own family, for comparison: for them `u ^ m / ℓ` is not an energy
flux without a further constant. Let the cascade stop where the Reynolds number of the scale is one: there the friction takes it.
* `scale_ratio`: **then the range across one direction is `L / η = Re ^ (m / (m + 1))`.** The `+ 1` is the friction: it is where the scale's own
  Reynolds number is one.
* `modes`: in `d` directions that is `Re ^ (d m / (m + 1))` modes. For `m = d = 3` it is `Re ^ (9/4)`, Kolmogorov's count (1941).

**The record.** Work `n ^ m` packed into `d` directions with one direction of time gives `n ^ (m d / (d + 1))` (`recordVolumeExp`). For matrix
multiplication `m = 3`: three indices, a trilinear form, as the triads are.

* `same_iff`: **the two exponents are equal exactly when `m = d`.** As functions of the dimension they differ: in two directions with `m = 3`,
  the formulas give `3/2` and `2`. Real two-dimensional turbulence has another cascade, so the first is only the formula's value.
* `nine_fourths_iff`: on `m = d`, the exponent is `9/4` exactly when `m = 3`.

**What this does not compare.** `ω = 9/4` is the growth of the rank of the matrix multiplication tensor in its size `n`. It has no `d` in it.
`same_iff` compares turbulence with the record's volume exponent, which equals `ω` only by `CancellationMeet`'s matching, with `ω` put in. And an
exponent depends on its base: in the linear resolution `N = L / η` the count of a flow is just `N ^ d`. To match `Re ^ (9/4)` with `n ^ (9/4)` one
needs a dictionary `n = f(Re)`. In `lean/omega-bridge` that is `ModeDictionary`, any monotone `f`, with the identity not assumed. There
`countermodel_drop_k41_dictionary_unconditional` shows that with `n ≈ Re ^ α` and `α < 3/4` a faithful record falls short of `Re ^ (9/4)`, and
`cut_clock_omega_nine_fourths_unconditional` shows that a record whose rank is held between two counts growing as `Re ^ (9/4)` has `n` growing
as `Re`. Either way the dictionary is put in.

**So in this formalisation, no: two steps are put in.** Both volume exponents are `m d / (k + 1)`. In turbulence `k` is the order `m` of the
interaction and the `+ 1` is the friction. In the record `k` is the number `d` of directions and the `+ 1` is time. They agree only with `m = d`,
and then `9/4` needs one `3`, as `m = 3` or `d = 3`. The workshop's `ThreeSlots` takes `m = 3` from two holders and a record, as a named
hypothesis, and calls `d = m` a count only. The other step is the dictionary between `n` and `Re`.

**Reading.** In each `9/4` the two `3`s change places. Turbulence is `d · m / (m + 1)`: the directions, times a share set where the friction
begins. The record is `m · d / (d + 1)`: the work, times a share set by the light cone. So one `3` counts directions on one side and work on the
other, which is the form of premise 43. What is proved of the friction is only that the `+ 1` enters through the rule that stops the cascade. That
turbulence's `9/4` is set at the edge of the reversible part, where the friction begins, is a reading.

**What is known already.** All of the turbulence at `m = 3` (Kolmogorov 1941). The family in `m` is this file's. That matrix multiplication has
the exponent `9/4` is in `openai/math`, through `lean/omega-bridge`; there `ω` is the growth of a tensor rank, which counts multiplications and is
also a property of the shape of the tensor, so it does not fall on one side of premise 43 only.

**What is taken.** The flux law and the stopping rule, with factors of order one dropped. **Not shown.** Why the order of the interaction and the
number of directions are the same. That `ω` is `recordVolumeExp` at all: `CancellationMeet` takes `ω` as an input and gives `d = 3`. -/

namespace DimensionalUnification.Hangs.SameExponent

open Real

/-- **THEOREM** (the range of one direction). With the flux `U ^ m / L` at every scale, the cascade stops at `η`, where the velocity
`(flux · η) ^ (1 / m)` times `η` is the viscosity `ν`. Then `L / η = Re ^ (m / (m + 1))`. -/
theorem scale_ratio {U L ν η m : ℝ} (hU : 0 < U) (hL : 0 < L) (hη : 0 < η) (hm : 0 < m)
    (h : (U ^ m / L * η) ^ (1 / m) * η = ν) : L / η = (U * L / ν) ^ (m / (m + 1)) := by
  have x0 : 0 < η / L := div_pos hη hL
  have e1 : U ^ m / L * η = U ^ m * (η / L) := by ring
  have e2 : (U ^ m * (η / L)) ^ (1 / m) = U * (η / L) ^ (1 / m) := by
    rw [mul_rpow (rpow_nonneg hU.le _) x0.le, ← rpow_mul hU.le, mul_one_div_cancel hm.ne', rpow_one]
  have hν : ν = U * L * (η / L) ^ ((m + 1) / m) := by
    rw [← h, e1, e2, show (m + 1) / m = 1 / m + 1 by field_simp; ring, rpow_add x0, rpow_one]
    field_simp
  have ν0 : 0 < ν := by rw [hν]; positivity
  have hq : η / L = (ν / (U * L)) ^ (m / (m + 1)) := by
    rw [hν, mul_div_cancel_left₀ _ (by positivity : U * L ≠ 0), ← rpow_mul x0.le,
      show (m + 1) / m * (m / (m + 1)) = 1 by field_simp, rpow_one]
  rw [← inv_div η L, hq, ← inv_rpow (by positivity), inv_div]

/-- **THEOREM** (the count of modes). In `d` directions, `Re ^ (d m / (m + 1))`. -/
theorem modes {U L ν η m : ℝ} (hU : 0 < U) (hL : 0 < L) (hη : 0 < η) (hm : 0 < m) (hν : 0 < ν)
    (h : (U ^ m / L * η) ^ (1 / m) * η = ν) (d : ℕ) : (L / η) ^ d = (U * L / ν) ^ ((d : ℝ) * m / (m + 1)) := by
  rw [scale_ratio hU hL hη hm h, ← rpow_natCast, ← rpow_mul (by positivity)]
  congr 1
  ring

/-- Turbulence's exponent: `d` directions, each `Re ^ (m / (m + 1))` across. -/
noncomputable def turbulence (m d : ℝ) : ℝ := d * m / (m + 1)

/-- The record's exponent: work `n ^ m` in `d` directions and time (`CancellationMeet.recordVolumeExp`). -/
noncomputable def record (m d : ℝ) : ℝ := m * d / (d + 1)

/-- **THEOREM** (where they meet). The two are equal exactly when the order of the interaction is the number of directions. -/
theorem same_iff {m d : ℝ} (hm : 0 < m) (hd : 0 < d) : turbulence m d = record m d ↔ m = d := by
  unfold turbulence record
  rw [div_eq_div_iff (by positivity) (by positivity)]
  constructor
  · intro h
    have : m * d * (d - m) = 0 := by linear_combination h
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h (by positivity)
    · linarith
  · rintro rfl
    ring

/-- **THEOREM** (and where that is 9/4). -/
theorem nine_fourths_iff {m : ℝ} (hm : 0 < m) : record m m = 9 / 4 ↔ m = 3 := by
  unfold record
  rw [div_eq_iff (by positivity)]
  constructor
  · intro h
    have : (m - 3) * (4 * m + 3) = 0 := by linear_combination 4 * h
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · linarith
  · rintro rfl
    norm_num

end DimensionalUnification.Hangs.SameExponent

#print axioms DimensionalUnification.Hangs.SameExponent.scale_ratio
#print axioms DimensionalUnification.Hangs.SameExponent.modes
#print axioms DimensionalUnification.Hangs.SameExponent.same_iff
#print axioms DimensionalUnification.Hangs.SameExponent.nine_fourths_iff
