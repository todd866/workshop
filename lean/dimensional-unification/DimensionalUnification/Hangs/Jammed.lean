import DimensionalUnification.Hangs.PhaseCut
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Gravity from jamming: a horizon is where space and time are just matched

The whole can oscillate in any number of forms, and space and time are one of them. While little else is there, that form is the leading
one. Put enough into one place and the rest matches it. That is what we take a horizon to be. **Area is how much can be jammed in before
that happens.**

So on a horizon two amounts are equal. `load` is the phase of all that has gone in, whatever its form. `room` is how much phase the area
can take. When more goes in, they can stay equal only if the area changes.

* `room_eq`: room that adds up from patch to patch, and is never less for more area, is one constant times the area. The constant is not
  put in.
* `einstein_iff_stays_matched`: **a horizon stays matched, to first order, exactly when Einstein's equation holds**, at every point and along
  every light ray. Newton's constant is `1 / (4 ħ η)`, where `η` is the room to each unit of area.
* `einstein_of_matched`: so if horizons are where the two are matched, Einstein's equation holds.

There is no record here, and no entropy, heat, temperature or second law. What goes past a horizon is not taken to be measured.

**What is taken.** That a horizon is where `load` and `room` are equal, and that this is so for every small patch of horizon, also the kind
that an observer who accelerates through nearly empty space has. That room goes with area, and not with volume. That each form of
oscillation counts by its phase alone: its energy, times one full turn of the boost, over `ħ`. That light is focused by curvature.

**What it does and does not do.** The premise is as strong as Einstein's equation, as in every argument of this kind since Jacobson's (1995).
What changes is what the premise says. **Not shown:** that space and time are a form of oscillation of the whole. That they lose the lead
when `load` reaches `room`: `Hangs/SaturationHorizon.lean` joins `ModeSaturation`'s prime-mode ceiling
`modeRoom s` directly to `einstein_of_matched` (taking `room a = modeRoom s * a` for a nonempty finite
set `s` of prime modes) and links larger `s` to weaker couplings via `OneSetting`. The size of `η`. `Light` looks at
the same surfaces as made of light, which has no clock.
-/

namespace DimensionalUnification.Geometry.Spacetime

open DimensionalUnification.S3 DimensionalUnification.S6 DimensionalUnification.Chain DimensionalUnification.FirstLaw
open Matrix Filter Topology

noncomputable section

/-- **Room goes in proportion to area**, if it adds up from patch to patch and more area always has more of it. -/
theorem room_eq (room : ℝ →+ ℝ) (more : ∀ a, 0 < a → 0 < room a) (a : ℝ) : room a = room 1 * a := by
  have mono : Monotone room := fun a b h => by
    rcases h.eq_or_lt with rfl | h
    · exact le_rfl
    · have := more (b - a) (sub_pos.2 h)
      rw [map_sub] at this
      linarith
  have := map_real_smul room (MeasureTheory.Measure.AddMonoidHom.continuous_of_measurable room mono.measurable) a 1
  simpa [mul_comm] using this

variable {d : ℕ} (S : Spacetime d) (K : Scales d)

/-- **A horizon stays matched exactly when Einstein's equation holds.** `area` and `load` are those of a small patch of horizon at `p`, as more
and more crosses it along `k`. -/
theorem einstein_iff_stays_matched (hd : 3 ≤ d) (room : ℝ →+ ℝ) (more : ∀ a, 0 < a → 0 < room a)
    (area load : Vec d → Vec d → ℝ → ℝ)
    (focus : ∀ p k, IsNull k → HasDerivAt (area p k) (S.deltaA K.c p k) 0)
    (crosses : ∀ p k, IsNull k → HasDerivAt (load p k) (S.phaseAcross K p k) 0) :
    (∀ p k, IsNull k → HasDerivAt (fun u => room (area p k u) - load p k u) 0 0) ↔
      ∃ Λ : ℝ, ∀ a b, einsteinTensor S.metric a b + C Λ * S.metric.g a b =
        C (8 * Real.pi * newtonG K.ħ (room 1)) * S.T a b := by
  let K' : Scales d := { K with η := room 1, η_pos := more 1 one_pos }
  rw [← S.einstein_iff_phase K' hd]
  refine forall_congr' fun p => forall_congr' fun k => imp_congr_right fun hk => ?_
  have h : HasDerivAt (fun u => room (area p k u) - load p k u) (room 1 * S.deltaA K.c p k - S.phaseAcross K p k) 0 := by
    simp_rw [room_eq room more (area p k _)]
    exact ((focus p k hk).const_mul _).sub (crosses p k hk)
  have e : S.phaseAcross K' p k = S.phaseAcross K p k := S.phaseAcross_indep K K' rfl rfl p k
  change _ ↔ room 1 * S.deltaA K.c p k = S.phaseAcross K' p k
  rw [e]
  exact ⟨fun h0 => sub_eq_zero.1 (h.unique h0), fun h0 => by rwa [sub_eq_zero.2 h0] at h⟩

/-- **Einstein's equation from jamming.** Let every small patch of horizon be where what has gone in just matches what its area can take, and
stay so as a little more crosses. Then Einstein's equation holds. -/
theorem einstein_of_matched (hd : 3 ≤ d) (room : ℝ →+ ℝ) (more : ∀ a, 0 < a → 0 < room a)
    (area load : Vec d → Vec d → ℝ → ℝ)
    (focus : ∀ p k, IsNull k → HasDerivAt (area p k) (S.deltaA K.c p k) 0)
    (crosses : ∀ p k, IsNull k → HasDerivAt (load p k) (S.phaseAcross K p k) 0)
    (matched : ∀ p k, IsNull k → ∀ᶠ u in 𝓝 0, load p k u = room (area p k u)) :
    ∃ Λ : ℝ, ∀ a b, einsteinTensor S.metric a b + C Λ * S.metric.g a b =
      C (8 * Real.pi * newtonG K.ħ (room 1)) * S.T a b :=
  (S.einstein_iff_stays_matched K hd room more area load focus crosses).mp fun p k hk =>
    (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ((matched p k hk).mono fun _ h => by simp [h])

end

end DimensionalUnification.Geometry.Spacetime

#print axioms DimensionalUnification.Geometry.Spacetime.room_eq
#print axioms DimensionalUnification.Geometry.Spacetime.einstein_iff_stays_matched
#print axioms DimensionalUnification.Geometry.Spacetime.einstein_of_matched
