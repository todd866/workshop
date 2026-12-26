import DimensionalUnification.Hangs.Required
import DimensionalUnification.Hangs.Favoured

/-!
# What changes when a setting changes

The author (24 December 2026): "one thing that we can also do is map 'what happens if our various free parameters are allowed to change?' Eg
gravity's strength could vary in our model, but a stronger or weaker gravity gives you a different universe."

`Required` asks which inputs a world like ours cannot do without. This file takes the ones that are free, turns them, and names what is different.

**One equation leaves a freedom that two do not.**
* `einstein_rescaled`: make `G` larger by any factor and all the energy smaller by the same factor. Einstein's equation holds in the one world
  exactly when it holds in the other, with the same geometry. So that equation alone cannot tell them apart.
* `strength_rescaled`: **quantum mechanics can.** With `ħ` held, the pure number `α = G m² / ħc` for bodies of mass `m` gets smaller by that factor.
  So it is another world: `more_stand` says that more bodies can stand in it.
* `both_keep_iff`: multiply `G` by `r` and every mass by `s`. **The geometry and `α` are both kept only if nothing was changed.** To keep `α` alone,
  with every length changed to match, is a true change of units.

**Is one strength favoured?** `Favoured` lets coupling cost nothing.
* `stronger_favoured`: then the stronger it is, the lower the free energy, with no best value. That comes from leaving out the freedom that is given
  up. `PartlyLocked` puts it in, and then what is favoured is always to be partly locked.

**What stands up.** Take `N` bodies of mass `m` in a ball of size `R`. They cannot share a state, so squeezing them costs momentum, and gravity
pays for squeezing. `energy` is the energy of each, with `β = α N^(2/3)` (`energy_of_size`).
* `stands_iff`: **there is one size at which the ball rests, exactly when `0 < β < 1`.** With no gravity nothing holds it together (`spreads`). From
  `β = 1` on, each step inward pays for the next, and nothing stops it (`falls`).
* `stands_iff_count`: so what stands has fewer than `α^(-3/2)` bodies. **Turn gravity up and what can stand is smaller. At `α = 1` a single body is
  already too many** (`nothing_stands`).
* `lit_iff`: let a ball be lit if, on the way to its rest, each body gives up at least a fraction `t` of the rest energy of the light particle.
  Then it is lit and stands exactly when `N` is between `(t (2 - t))^(3/4) α^(-3/2)` and `α^(-3/2)`.
* `same_stars`: **both ends move together. So as long as `α` is far below one, the strength of gravity does not decide whether there are stars. It
  decides how large they are.** Near `α = 1` there is no room left for a whole number of bodies.

**The dimension of space.** In `k + 2` dimensions of space the pull goes by the power `k` of the squeeze.
* `no_floor`: **in four dimensions or more, any gravity at all, however weak, leaves the energy with no lowest value.** Three is the most in which
  the strength is a setting that can be turned and still leave something standing.

**The cosmological constant.** Outside a round mass `m`, in units with `G = c = 1`, something can be held still at `r` when
`1 - 2m/r - Λr²/3` is above zero.
* `still_iff`: **there is such a place exactly when `9 Λ m² < 1`.** So for `Λ ≤ 0` there always is, and a larger `Λ` allows only smaller masses.

**How this is meant.** The settings belong to the program that runs, and the whole has room for all of them. In `Jammed`, `G = 1 / (4ħη)`, with `η`
the room to each unit of area. So stronger gravity is less room to each area, and a horizon comes sooner. `stands_iff_count` says how soon for matter
that is not hot: this is where "enough mass" begins.

**What it gives for our world.** For the proton `α` is `5.9 × 10⁻³⁹`, and `α^(-3/2)` is `2.2 × 10⁵⁷` protons, or `1.9` suns. The sun has
`1.2 × 10⁵⁷`. For the sun to stand once it is cold, `α` has to be below `N^(-2/3)`, about `9 × 10⁻³⁹`. That is an upper limit, and there is none
from below but zero.

**What is known already.** All of the physics. The limit is that of Chandrasekhar (1931), in the form that Landau gave it (1932). That stars take
`α^(-3/2)` bodies whatever `α` is, is in Carr and Rees (1979), and Adams (2008) worked out stars for other constants. Weinberg (1987) bounded `Λ`
by what can gather. `9 Λ m² < 1` is the limit of Schwarzschild-de Sitter space. For orbits, `lean/mathlib/Unification` has `OrbitStability`
(stable circular orbits need fewer than four dimensions) and `LambdaOrbits` (the same with `Λ`).

**What is taken.** Newton's gravity, with factors of order one dropped, and bodies that cannot share a state. So the limit is a scale. Einstein's
theory stops a ball somewhat before it. That matter cools to its rest. That what lights a star is an energy per body, set by other forces, which are
held fixed. In `energy` the mass that makes the pressure (`μ`, the electron's) and the mass that gravitates (`m`) are two settings.

**Not shown.** That our strength is singled out: nothing here does that. That the strength is free to change, so that worlds of different strengths
compete at all. How long a star lasts, which does go by `α`. On the thesis gap linking `η`, the
constant of `CouplingIsEnergy` and the scale `c` of `Favoured` / `PartlyLocked`, see
`Hangs/OneSetting.lean`, which joins them under one `η` (taking fixed reference scales `ħ, m, r, kT, τ`
and the dimensional identifications stated there).
-/

namespace DimensionalUnification.Hangs.Settings

open Real Set
open DimensionalUnification.Geometry DimensionalUnification.Favoured

noncomputable section

/-! ## The strength of gravity against the contents -/

/-- The same geometry with all the energy in it multiplied by `r`. -/
def scaled {d : ℕ} (S : Spacetime d) (r : ℝ) : Spacetime d where
  metric := S.metric
  frame := S.frame
  T := (C r : Scalar d) • S.T
  T_symm := S.T_symm.smul _
  conserved b := by rw [divTensor_const_smul, S.conserved, mul_zero]

/-- **THEOREM** (what Einstein's equation cannot see). Make gravity `r` times as strong and the energy `r` times as small, and the same
geometry obeys it. -/
theorem einstein_rescaled {d : ℕ} (S : Spacetime d) {r : ℝ} (hr : r ≠ 0) (G : ℝ) :
    (scaled S r⁻¹).EinsteinHolds (r * G) ↔ S.EinsteinHolds G := by
  refine exists_congr fun Λ => forall_congr' fun a => forall_congr' fun b => ?_
  have e : (C (8 * π * (r * G)) * (C r⁻¹ * S.T a b) : Scalar d) = C (8 * π * G) * S.T a b := by
    have : (C (8 * π * (r * G)) * C r⁻¹ : Scalar d) = C (8 * π * G) := by
      ext p
      change 8 * π * (r * G) * r⁻¹ = 8 * π * G
      field_simp
    rw [← mul_assoc, this]
  exact Eq.congr_right e

/-- The strength of gravity between two bodies of mass `m`, as a pure number (`c = 1`). -/
def strength (ħ G m : ℝ) : ℝ := G * m ^ 2 / ħ

/-- **THEOREM** (what quantum mechanics sees). The change that `einstein_rescaled` cannot see divides the strength by `r`. -/
theorem strength_rescaled {r : ℝ} (hr : r ≠ 0) (ħ G m : ℝ) : strength ħ (r * G) (r⁻¹ * m) = strength ħ G m / r := by
  rw [strength, strength]
  field_simp

/-- **THEOREM** (nothing left to turn). Multiply `G` by `r` and every mass by `s`. `G` times the energy, which is all that the geometry sees, and the
strength are both kept only if `r = s = 1`. -/
theorem both_keep_iff {ħ G m r s : ℝ} (hħ : 0 < ħ) (hG : 0 < G) (hm : 0 < m) (hs : 0 < s) :
    (r * G * (s * m) = G * m ∧ strength ħ (r * G) (s * m) = strength ħ G m) ↔ r = 1 ∧ s = 1 := by
  constructor
  · rintro ⟨h1, h2⟩
    have a : r * s = 1 := mul_right_cancel₀ (mul_pos hG hm).ne' (by linarith)
    have e : strength ħ (r * G) (s * m) = r * s * s * strength ħ G m := by rw [strength, strength]; ring
    have p : 0 < strength ħ G m := by rw [strength]; positivity
    rw [e, a, one_mul] at h2
    have b : s = 1 := mul_right_cancel₀ p.ne' (by linarith)
    exact ⟨by rw [b, mul_one] at a; exact a, b⟩
  · rintro ⟨rfl, rfl⟩
    simp

/-- **THEOREM** (if coupling costs nothing). A stronger coupling to the common mode always gives a larger partition function. -/
theorem stronger_favoured {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] {K : Finset ℝ} (h1 : (1 : ℝ) ∈ K) {c c' : ℝ} (h0 : 0 ≤ c)
    (h : c < c') : partition ι c K < partition ι c' K := by
  have sq : c ^ 2 < c' ^ 2 := by nlinarith
  refine Finset.sum_lt_sum (fun s _ => ?_) ⟨fun _ => 1, by simp [configs, h1], ?_⟩
  · rw [weight_eq, weight_eq, exp_le_exp]
    nlinarith [sq_nonneg (∑ i, s i)]
  · have : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
    rw [weight_eq, weight_eq, exp_lt_exp]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    nlinarith [pow_pos this 2]

/-! ## What stands up -/

variable {μ β α t N x : ℝ} {k : ℕ}

/-- **The energy of each body** at the squeeze `x` (its momentum): what it costs to be squeezed, less what gravity pays. In three dimensions of
space `k = 1`. -/
def energy (k : ℕ) (μ β x : ℝ) : ℝ := √(x ^ 2 + μ ^ 2) - β * x ^ k

/-- `N` bodies in a ball of size `R`, in units with `ħ = c = 1`: each has the momentum `N^(1/3) / R`, and gravity gives it `α N / R`. -/
theorem energy_of_size (hN : 0 < N) (R : ℝ) :
    √((N ^ (1 / 3 : ℝ) / R) ^ 2 + μ ^ 2) - α * N / R = energy 1 μ (α * N ^ (2 / 3 : ℝ)) (N ^ (1 / 3 : ℝ) / R) := by
  have h : N ^ (2 / 3 : ℝ) * N ^ (1 / 3 : ℝ) = N := by rw [← rpow_add hN]; norm_num
  rw [energy, pow_one, show α * N ^ (2 / 3 : ℝ) * (N ^ (1 / 3 : ℝ) / R) = α * (N ^ (2 / 3 : ℝ) * N ^ (1 / 3 : ℝ)) / R by ring, h]

/-- With no gravity, or less, a ball always gains by spreading. -/
theorem spreads (hβ : β ≤ 0) : StrictMonoOn (energy 1 μ β) (Ioi 0) := fun x hx y hy h => by
  have hx : 0 < x := hx
  have : √(x ^ 2 + μ ^ 2) < √(y ^ 2 + μ ^ 2) := sqrt_lt_sqrt (by positivity) (by nlinarith)
  simp only [energy, pow_one]
  nlinarith

/-- **THEOREM** (nothing stops it). From `β = 1` on, every squeeze pays. -/
theorem falls (hμ : 0 < μ) (hβ : 1 ≤ β) : StrictAntiOn (energy 1 μ β) (Ioi 0) := fun x hx y hy h => by
  have hx : 0 < x := hx
  have hs : x < √(x ^ 2 + μ ^ 2) := lt_sqrt_of_sq_lt (by nlinarith)
  have hq : √(x ^ 2 + μ ^ 2) ^ 2 = x ^ 2 + μ ^ 2 := sq_sqrt (by positivity)
  have : √(y ^ 2 + μ ^ 2) < √(x ^ 2 + μ ^ 2) + (y - x) := by
    rw [sqrt_lt' (by linarith)]
    nlinarith [mul_pos (sub_pos.2 h) (sub_pos.2 hs)]
  simp only [energy, pow_one]
  nlinarith

/-- Where it rests. -/
def rest (μ β : ℝ) : ℝ := μ * β / √(1 - β ^ 2)

theorem root_pos (h0 : 0 < β) (h1 : β < 1) : 0 < √(1 - β ^ 2) := sqrt_pos.2 (by nlinarith)

theorem rest_pos (hμ : 0 < μ) (h0 : 0 < β) (h1 : β < 1) : 0 < rest μ β := div_pos (mul_pos hμ h0) (root_pos h0 h1)

theorem energy_rest (hμ : 0 < μ) (h0 : 0 < β) (h1 : β < 1) : energy 1 μ β (rest μ β) = μ * √(1 - β ^ 2) := by
  have hs := root_pos h0 h1
  have hq : √(1 - β ^ 2) ^ 2 = 1 - β ^ 2 := sq_sqrt (by nlinarith)
  have e : rest μ β ^ 2 + μ ^ 2 = (μ / √(1 - β ^ 2)) ^ 2 := by
    rw [rest, div_pow, div_pow, div_add' _ _ _ (pow_pos hs 2).ne', hq]; ring
  rw [energy, e, sqrt_sq (div_pos hμ hs).le, rest, pow_one]
  field_simp
  rw [hq]

theorem gap (hβ : β ^ 2 ≤ 1) (y : ℝ) : y ^ 2 + μ ^ 2 - (β * y + μ * √(1 - β ^ 2)) ^ 2 = (√(1 - β ^ 2) * y - μ * β) ^ 2 := by
  have hq : √(1 - β ^ 2) ^ 2 = 1 - β ^ 2 := sq_sqrt (by linarith)
  linear_combination (-(y ^ 2) - μ ^ 2) * hq

/-- No size has less energy than the rest. -/
theorem least (h0 : 0 < β) (h1 : β < 1) (y : ℝ) : μ * √(1 - β ^ 2) ≤ energy 1 μ β y := by
  have := gap (μ := μ) (by nlinarith : β ^ 2 ≤ 1) y
  have : β * y + μ * √(1 - β ^ 2) ≤ √(y ^ 2 + μ ^ 2) := le_sqrt_of_sq_le (by nlinarith [sq_nonneg (√(1 - β ^ 2) * y - μ * β)])
  rw [energy, pow_one]
  linarith

/-- **THEOREM** (what stands). There is a size at which the ball has less energy than at any other exactly when `0 < β < 1`. -/
theorem stands_iff (hμ : 0 < μ) : (∃ x > 0, ∀ y > 0, y ≠ x → energy 1 μ β x < energy 1 μ β y) ↔ 0 < β ∧ β < 1 := by
  refine ⟨fun ⟨x, hx, h⟩ => ⟨?_, ?_⟩, fun ⟨h0, h1⟩ => ⟨rest μ β, rest_pos hμ h0 h1, fun y hy hne => ?_⟩⟩
  · by_contra! hβ
    exact lt_asymm (h (x / 2) (by positivity) (by linarith)) (spreads hβ (mem_Ioi.2 (by positivity)) (mem_Ioi.2 hx) (by linarith))
  · by_contra! hβ
    exact lt_asymm (h (2 * x) (by positivity) (by linarith)) (falls hμ hβ (mem_Ioi.2 hx) (mem_Ioi.2 (by positivity)) (by linarith))
  · have hs := root_pos h0 h1
    have hd : √(1 - β ^ 2) * y - μ * β ≠ 0 := fun h => hne (by rw [rest, eq_div_iff hs.ne']; linarith)
    have : β * y + μ * √(1 - β ^ 2) < √(y ^ 2 + μ ^ 2) := by
      refine lt_sqrt_of_sq_lt ?_
      have e := gap (μ := μ) (by nlinarith : β ^ 2 ≤ 1) y
      have := pow_pos (abs_pos.2 hd) 2
      rw [sq_abs] at this
      linarith
    rw [energy_rest hμ h0 h1, energy, pow_one]
    linarith

/-- The squeeze of gravity is less than `b` exactly when there are few enough bodies. -/
theorem pull_lt_iff {b : ℝ} (hα : 0 < α) (hN : 0 < N) (hb : 0 < b) : α * N ^ (2 / 3 : ℝ) < b ↔ N < b ^ (3 / 2 : ℝ) * α ^ (-(3 / 2) : ℝ) := by
  have e : (b ^ (3 / 2 : ℝ) * α ^ (-(3 / 2) : ℝ)) ^ (2 / 3 : ℝ) = b / α := by
    rw [mul_rpow (by positivity) (by positivity), ← rpow_mul hb.le, ← rpow_mul hα.le, div_eq_mul_inv]
    norm_num [rpow_neg_one, div_eq_mul_inv]
  rw [← rpow_lt_rpow_iff hN.le (by positivity) (by norm_num : (0 : ℝ) < 2 / 3), e, lt_div_iff₀ hα, mul_comm]

/-- **THEOREM** (how much can stand). Under gravity of the strength `α`, `N` bodies have a size to rest at exactly when `N < α^(-3/2)`. -/
theorem stands_iff_count (hμ : 0 < μ) (hα : 0 < α) (hN : 0 < N) :
    (∃ x > 0, ∀ y > 0, y ≠ x → energy 1 μ (α * N ^ (2 / 3 : ℝ)) x < energy 1 μ (α * N ^ (2 / 3 : ℝ)) y) ↔ N < α ^ (-(3 / 2) : ℝ) := by
  rw [stands_iff hμ, and_iff_right (by positivity), pull_lt_iff hα hN one_pos, one_rpow, one_mul]

/-- **THEOREM** (another world). Make `G` larger by `r > 1` and all energy smaller by `r`. The most bodies that can stand gets larger. -/
theorem more_stand {ħ G m r : ℝ} (hħ : 0 < ħ) (hG : 0 < G) (hm : 0 < m) (hr : 1 < r) :
    strength ħ G m ^ (-(3 / 2) : ℝ) < strength ħ (r * G) (r⁻¹ * m) ^ (-(3 / 2) : ℝ) := by
  have p : 0 < strength ħ G m := by rw [strength]; positivity
  rw [strength_rescaled (by linarith)]
  exact rpow_lt_rpow_of_neg (by positivity) (div_lt_self p hr) (by norm_num)

/-- **THEOREM** (too strong for anything). From `α = 1` on, not even one body stands. -/
theorem nothing_stands (hμ : 0 < μ) (hα : 1 ≤ α) (hN : 1 ≤ N) :
    ¬∃ x > 0, ∀ y > 0, y ≠ x → energy 1 μ (α * N ^ (2 / 3 : ℝ)) x < energy 1 μ (α * N ^ (2 / 3 : ℝ)) y := by
  rw [stands_iff_count hμ (by linarith) (by linarith), not_lt]
  exact (rpow_le_one_of_one_le_of_nonpos hα (by norm_num)).trans hN

/-- **Lit, and standing**: it has a rest, and on the way there each body gives up at least the fraction `t` of the energy `μ` that it has when all are
far apart. -/
def Lit (μ t α N : ℝ) : Prop :=
  ∃ x > 0, (∀ y > 0, y ≠ x → energy 1 μ (α * N ^ (2 / 3 : ℝ)) x < energy 1 μ (α * N ^ (2 / 3 : ℝ)) y) ∧
    t * μ ≤ energy 1 μ (α * N ^ (2 / 3 : ℝ)) 0 - energy 1 μ (α * N ^ (2 / 3 : ℝ)) x

/-- **THEOREM** (how large stars are). Both ends go by `α^(-3/2)`. -/
theorem lit_iff (hμ : 0 < μ) (h0 : 0 < t) (h1 : t < 1) (hα : 0 < α) (hN : 0 < N) :
    Lit μ t α N ↔ (t * (2 - t)) ^ (3 / 4 : ℝ) * α ^ (-(3 / 2) : ℝ) ≤ N ∧ N < α ^ (-(3 / 2) : ℝ) := by
  set β := α * N ^ (2 / 3 : ℝ) with hβ
  have hp : 0 < t * (2 - t) := mul_pos h0 (by linarith)
  have b0 : 0 < β := by positivity
  have far : energy 1 μ β 0 = μ := by simp [energy, sqrt_sq hμ.le]
  have low : (t * (2 - t)) ^ (3 / 4 : ℝ) * α ^ (-(3 / 2) : ℝ) ≤ N ↔ √(t * (2 - t)) ≤ β := by
    rw [← not_lt, ← not_lt, pull_lt_iff hα hN (sqrt_pos.2 hp), sqrt_eq_rpow, ← rpow_mul hp.le]
    norm_num
  have gives (b1 : β < 1) : t * μ ≤ μ - μ * √(1 - β ^ 2) ↔ √(t * (2 - t)) ≤ β := by
    rw [sqrt_le_left b0.le, show (t * μ ≤ μ - μ * √(1 - β ^ 2)) ↔ √(1 - β ^ 2) ≤ 1 - t from
      ⟨fun h => le_of_mul_le_mul_left (by linarith) hμ, fun h => by nlinarith⟩, sqrt_le_left (by linarith)]
    constructor <;> intro h <;> nlinarith
  rw [low, ← stands_iff_count hμ hα hN, ← hβ]
  constructor
  · rintro ⟨x, hx, h, hl⟩
    obtain ⟨_, b1⟩ := (stands_iff hμ).1 ⟨x, hx, h⟩
    refine ⟨(gives b1).1 ?_, x, hx, h⟩
    have := least (μ := μ) b0 b1 x
    rw [← hβ, far] at hl
    linarith
  · rintro ⟨hl, x, hx, h⟩
    obtain ⟨_, b1⟩ := (stands_iff hμ).1 ⟨x, hx, h⟩
    refine ⟨x, hx, h, ?_⟩
    have : energy 1 μ β x ≤ μ * √(1 - β ^ 2) := by
      rw [← energy_rest hμ b0 b1]
      by_cases e : rest μ β = x
      · rw [e]
      · exact (h _ (rest_pos hμ b0 b1) e).le
    have := (gives b1).2 hl
    rw [far]
    linarith

/-- **THEOREM** (stars at every strength). Make gravity `s` times as strong. The stars are those of before, each with `s^(-3/2)` times as many
bodies. -/
theorem same_stars {s : ℝ} (hμ : 0 < μ) (h0 : 0 < t) (h1 : t < 1) (hα : 0 < α) (hN : 0 < N) (hs : 0 < s) :
    Lit μ t (s * α) (s ^ (-(3 / 2) : ℝ) * N) ↔ Lit μ t α N := by
  have p : 0 < s ^ (-(3 / 2) : ℝ) := by positivity
  rw [lit_iff hμ h0 h1 (by positivity) (by positivity), lit_iff hμ h0 h1 hα hN, mul_rpow hs.le hα.le, mul_left_comm,
    mul_le_mul_iff_right₀ p, mul_lt_mul_iff_right₀ p]

/-- **THEOREM** (more than three dimensions). Let gravity go by the second power of the squeeze or more, as it does in four dimensions of space or
more. Then however weak it is, the energy has no lowest value. -/
theorem no_floor (hk : 2 ≤ k) (hμ : 0 < μ) (hβ : 0 < β) (B : ℝ) : ∃ x > 0, energy k μ β x < B := by
  set x := max 1 ((|B| + μ + 2) / β)
  have x1 : 1 ≤ x := le_max_left _ _
  have x2 : |B| + μ + 2 ≤ x * β := (div_le_iff₀ hβ).1 (le_max_right _ _)
  have r : √(x ^ 2 + μ ^ 2) ≤ x + μ := sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  have pw : β * x ^ 2 ≤ β * x ^ k := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ x1 hk) hβ.le
  refine ⟨x, by linarith, ?_⟩
  have := neg_abs_le B
  have := abs_nonneg B
  rw [energy]
  nlinarith [mul_le_mul_of_nonneg_left x2 (by linarith : (0 : ℝ) ≤ x)]

/-! ## The cosmological constant -/

/-- **THEOREM** (room to be held still). Outside a mass `m` there is a place where something can be held still exactly when `9 Λ m² < 1`. -/
theorem still_iff {m Λ : ℝ} (hm : 0 < m) : (∃ r > 0, 0 < 1 - 2 * m / r - Λ * r ^ 2 / 3) ↔ 9 * Λ * m ^ 2 < 1 := by
  constructor
  · rintro ⟨r, hr, h⟩
    by_contra! hL
    have e : (1 - 2 * m / r - Λ * r ^ 2 / 3) * (27 * m ^ 2 * r) =
        -((r - 3 * m) ^ 2 * (r + 6 * m)) - (9 * Λ * m ^ 2 - 1) * r ^ 3 := by field_simp; ring
    have a : 0 < (1 - 2 * m / r - Λ * r ^ 2 / 3) * (27 * m ^ 2 * r) := by positivity
    have b : 0 ≤ (r - 3 * m) ^ 2 * (r + 6 * m) := by positivity
    have c : 0 ≤ (9 * Λ * m ^ 2 - 1) * r ^ 3 := mul_nonneg (by linarith) (by positivity)
    linarith
  · intro h
    refine ⟨3 * m, by positivity, ?_⟩
    have : 2 * m / (3 * m) = 2 / 3 := by field_simp
    rw [this]
    nlinarith

end

end DimensionalUnification.Hangs.Settings

#print axioms DimensionalUnification.Hangs.Settings.einstein_rescaled
#print axioms DimensionalUnification.Hangs.Settings.strength_rescaled
#print axioms DimensionalUnification.Hangs.Settings.both_keep_iff
#print axioms DimensionalUnification.Hangs.Settings.stronger_favoured
#print axioms DimensionalUnification.Hangs.Settings.more_stand
#print axioms DimensionalUnification.Hangs.Settings.stands_iff
#print axioms DimensionalUnification.Hangs.Settings.stands_iff_count
#print axioms DimensionalUnification.Hangs.Settings.nothing_stands
#print axioms DimensionalUnification.Hangs.Settings.lit_iff
#print axioms DimensionalUnification.Hangs.Settings.same_stars
#print axioms DimensionalUnification.Hangs.Settings.no_floor
#print axioms DimensionalUnification.Hangs.Settings.still_iff
