import DimensionalUnification.Hangs.Expanding
import DimensionalUnification.Hangs.FirstLaw
import DimensionalUnification.Hangs.OneRule

/-!
# Gravity without entropy: the phase that crosses, read from the curvature

A horizon's temperature is `ħκ/2π`, and the energy that crosses is measured by the boost, so it carries the factor `κ` too. Their ratio, which
thermodynamics calls an entropy, is an energy times a time over `ħ`: the **phase** that the crossing energy turns through in one full turn of the
boost, `2π/κ` of the boost's own time.

  `δQ / T = δQ · (2π/κ) / ħ`

* `phaseAcross_eq`, `phaseAcross_indep`: the acceleration `κ` cancels. Observers with different accelerations read one phase.
* `entropy_is_phase`: energy over temperature is that phase.
* `einstein_iff_phase`: `η` times the change of area is the phase that crosses, at every null crossing, **exactly when** Einstein's
  equation holds.
* `einstein_of_one_rule`: **area need not be named.** Let the phase that crosses be read from the curvature by one linear rule, the
  same for every observer and at every point. Then area reads the phase, at one rate `η`, and Einstein's equation holds with
  `G = 1/(4ħη)`. The sign of `η` takes one crossing that brings phase and adds area. Its size is left free.

**What is known already.** The vacuum cut at a horizon has `2π` times the boost's generator as its own generator (Bisognano and
Wichmann, 1976), so energy over temperature is `2π` times the change of the boost's generator. Chirco, Haggard, Riello and Rovelli rest
Jacobson's derivation on this (arXiv:1401.5262, eq. 50). "Phase" is a name for that quantity. In loop gravity they also get area from
the boost's generator, by a relation between the two that is a premise there, with a discrete spectrum of area. Neither is used here.

**What this does and does not do.** `einstein_iff_phase` is the Clausius relation with the temperature written out, and is as strong
as `Cut.Holds`. `einstein_of_one_rule` is as strong too: wherever Einstein's equation holds there is such a rule
(`one_rule_of_einstein`), and an expanding universe full of matter is one such place (`one_rule_holds`). So no strength is saved.
What is gained is that the premise names no entropy, temperature, bath or thermal state, and that area comes out of it. **Still
assumed:** that the phase of what crosses is read from the curvature at all, by a rule that is linear. The full turn, `2π`, sets only
the unit of `η` here. That a view finds the temperature `ħκ/2π` is `Unruh`.
-/

namespace DimensionalUnification.Geometry.Spacetime

open DimensionalUnification.S3 DimensionalUnification.S6 DimensionalUnification.Chain DimensionalUnification.FirstLaw
open Matrix

noncomputable section

variable {d : ℕ} (S : Spacetime d) (K : Scales d)

/-- **One full turn of the boost** at `p`, in the boost's own time. -/
def turn (p : Vec d) : ℝ := 2 * Real.pi / K.κ p

/-- **The phase that crosses**: the phase that the energy crossing at `p` along `k` turns through in one full turn of the boost. -/
def phaseAcross (p k : Vec d) : ℝ := S.heatAcross K p k * turn K p / K.ħ

/-- **The phase depends on no observer.** The acceleration cancels. -/
theorem phaseAcross_eq (p k : Vec d) :
    S.phaseAcross K p k = 2 * Real.pi * K.c * (k ⬝ᵥ (S.That p *ᵥ k)) / K.ħ := by
  have hκ := (K.κ_pos p).ne'
  have hħ := K.ħ_pos.ne'
  unfold phaseAcross turn heatAcross
  simp only [field]
  field_simp

/-- **Two observers, one phase.** Scales that differ only in the acceleration give the same phase at every crossing. -/
theorem phaseAcross_indep (K' : Scales d) (hħ : K'.ħ = K.ħ) (hc : K'.c = K.c) (p k : Vec d) :
    S.phaseAcross K' p k = S.phaseAcross K p k := by
  rw [phaseAcross_eq, phaseAcross_eq, hħ, hc]

theorem bath_kT (p : Vec d) : (S.bath K p).kT = K.ħ * K.κ p / (2 * Real.pi) := rfl

/-- **The thermodynamic entropy is the phase.** Energy over temperature, at every crossing. -/
theorem entropy_is_phase (p k : Vec d) : S.heatAcross K p k / (S.bath K p).kT = S.phaseAcross K p k := by
  have hκ := (K.κ_pos p).ne'
  have hħ := K.ħ_pos.ne'
  rw [bath_kT, phaseAcross, turn]
  field_simp

/-- **Area reads the phase that crosses, exactly when Einstein's equation holds.** No entropy, temperature, bath or thermal state
appears in the premise. -/
theorem einstein_iff_phase (hd : 3 ≤ d) :
    (∀ p k, IsNull k → K.η * S.deltaA K.c p k = S.phaseAcross K p k) ↔
      ∃ Λ : ℝ, ∀ a b, einsteinTensor S.metric a b + C Λ * S.metric.g a b =
        C (8 * Real.pi * newtonG K.ħ K.η) * S.T a b := by
  rw [← S.einstein_iff_absorbed K hd]
  refine forall_congr' fun p => forall_congr' fun k => imp_congr_right fun _ => ?_
  have hT := (S.bath K p).hkT
  rw [absorbed_iff, ← entropy_is_phase, areaEntropy, eq_div_iff hT.ne']
  constructor <;> intro h <;> linarith

/-- **Einstein's equation from one rule, with no entropy and no area put in.** The phase that crosses is what one rule reads of the
curvature, and one crossing brings phase and adds area. Then area reads the phase at one rate `η`, and Einstein's equation holds. -/
theorem einstein_of_one_rule (hd : 3 ≤ d) (curv : Vec d → OneRule.Curvature d)
    (hric : ∀ p k, IsNull k → (curv p).focusing k = k ⬝ᵥ (S.Rhat p *ᵥ k)) (rule : OneRule.Rule d)
    (reads : ∀ p k, IsNull k → S.phaseAcross K p k = rule.read k (curv p))
    (some : ∃ p k, IsNull k ∧ 0 < S.phaseAcross K p k ∧ 0 < S.deltaA K.c p k) :
    ∃ η : ℝ, 0 < η ∧ (∀ p k, IsNull k → η * S.deltaA K.c p k = S.phaseAcross K p k) ∧
      ∃ Λ : ℝ, ∀ a b, einsteinTensor S.metric a b + C Λ * S.metric.g a b =
        C (8 * Real.pi * newtonG K.ħ η) * S.T a b := by
  obtain ⟨r, hr⟩ := rule.eq_focusing hd
  have hc := K.c_pos.ne'
  have area : ∀ p k, IsNull k → r / K.c * S.deltaA K.c p k = S.phaseAcross K p k := fun p k hk => by
    rw [reads p k hk, hr _ _ hk, hric p k hk, S.deltaA_eq K.c p k hk]
    field_simp
  obtain ⟨p, k, hk, h1, h2⟩ := some
  have pos : 0 < r / K.c := by
    rw [← area p k hk] at h1
    exact (pos_iff_pos_of_mul_pos h1).mpr h2
  refine ⟨r / K.c, pos, area, ?_⟩
  let K' : Scales d := { K with η := r / K.c, η_pos := pos }
  exact (S.einstein_iff_phase K' hd).mp fun p k hk => (area p k hk).trans (S.phaseAcross_indep K' K rfl rfl p k)

/-- **The premise is as strong as the conclusion.** Wherever Einstein's equation holds, one rule reads the phase from the curvature. -/
theorem one_rule_of_einstein (hd : 3 ≤ d)
    (h : ∃ Λ : ℝ, ∀ a b, einsteinTensor S.metric a b + C Λ * S.metric.g a b = C (8 * Real.pi * newtonG K.ħ K.η) * S.T a b) :
    ∃ (curv : Vec d → OneRule.Curvature d) (rule : OneRule.Rule d),
      (∀ p k, IsNull k → (curv p).focusing k = k ⬝ᵥ (S.Rhat p *ᵥ k)) ∧
        ∀ p k, IsNull k → S.phaseAcross K p k = rule.read k (curv p) := by
  have sym : ∀ p, (S.Rhat p).IsSymm := fun p => (S.frame p).components_symm (ricci_symmetric S.metric)
  choose curv hcurv using fun p => OneRule.exists_curvature hd (sym p)
  refine ⟨curv, OneRule.focusRule d (K.η * K.c), hcurv, fun p k hk => ?_⟩
  change _ = K.η * K.c * _
  rw [← (S.einstein_iff_phase K hd).mpr h p k hk, S.deltaA_eq K.c p k hk, hcurv p k hk]
  ring

/-- **The premises hold together, with matter at every point.** The expanding universe meets them all, and phase crosses its horizons. -/
theorem one_rule_holds [NeZero d] (hd : 3 ≤ d) :
    ∃ (S : Spacetime d) (curv : Vec d → OneRule.Curvature d) (rule : OneRule.Rule d),
      (∀ p k, IsNull k → (curv p).focusing k = k ⬝ᵥ (S.Rhat p *ᵥ k)) ∧
        (∀ p k, IsNull k → S.phaseAcross K p k = rule.read k (curv p)) ∧
          ∃ p k, IsNull k ∧ 0 < S.phaseAcross K p k ∧ 0 < S.deltaA K.c p k := by
  let S := (Expanding.expanding d (Expanding.strength_pos K hd).ne').spacetime
  have hE : ∃ Λ : ℝ, ∀ a b, einsteinTensor S.metric a b + C Λ * S.metric.g a b =
      C (8 * Real.pi * newtonG K.ħ K.η) * S.T a b :=
    ⟨0, Expanding.einstein (Expanding.strength_pos K hd).ne' (Expanding.strength_sq K hd)⟩
  obtain ⟨curv, rule, h1, h2⟩ := S.one_rule_of_einstein K hd hE
  have hk := isNull_time_add_space hd ⟨1, by omega⟩ one_ne_zero 1 (by norm_num)
  have hp : 0 < S.phaseAcross K 0 _ :=
    div_pos (mul_pos (Expanding.heat_pos K hd 0 _ hk) (div_pos Real.two_pi_pos (K.κ_pos 0))) K.ħ_pos
  refine ⟨S, curv, rule, h1, h2, 0, _, hk, hp, ?_⟩
  rw [← (S.einstein_iff_phase K hd).mpr hE 0 _ hk] at hp
  exact (pos_iff_pos_of_mul_pos hp).mp K.η_pos

end

end DimensionalUnification.Geometry.Spacetime

#print axioms DimensionalUnification.Geometry.Spacetime.phaseAcross_eq
#print axioms DimensionalUnification.Geometry.Spacetime.phaseAcross_indep
#print axioms DimensionalUnification.Geometry.Spacetime.entropy_is_phase
#print axioms DimensionalUnification.Geometry.Spacetime.einstein_iff_phase
#print axioms DimensionalUnification.Geometry.Spacetime.einstein_of_one_rule
#print axioms DimensionalUnification.Geometry.Spacetime.one_rule_of_einstein
#print axioms DimensionalUnification.Geometry.Spacetime.one_rule_holds
