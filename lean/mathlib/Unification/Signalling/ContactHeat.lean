import Unification.Signalling.ContactMemory
import Unification.EntropyCertificateFeedback

/-! The entropy drop for clearing the old port while keeping the new one.
Rows index the new bit. Columns index the previous bit. -/
namespace Unification.Signalling.ContactHeat
open Unification.Landauer Unification.FeedbackBound Unification.EntropyCertificate

def counts (n : ℕ) (i j : Fin 2) : ℕ := if i = j then n-1 else 1

theorem low :
    (1:ℝ)/4 ≤ condEntropy (counts 22) ∧ condEntropy (counts 22) < 3/11 := by
  constructor
  · exact (certificate_iff_cond_entropy (counts 22) 4 1 (by decide) (by decide)).mp
      (by decide)
  · exact lt_of_not_ge (fun h =>
      (show ¬ Certificate (counts 22) 11 3 by decide)
        ((certificate_iff_cond_entropy (counts 22) 11 3 (by decide) (by decide)).mpr h))

theorem high : (1:ℝ)/3 ≤ condEntropy (counts 16) := by
  exact (certificate_iff_cond_entropy (counts 16) 3 1 (by decide) (by decide)).mp
    (by decide)

theorem reset (n : ℕ) (hn : 0 < totalMass (counts n)) {bath : ThermalBath}
    (p : ThermodynamicProcess (Ω := Fin 2 × Fin 2) bath)
    (before : p.initial = empiricalJoint (counts n) hn)
    (after : p.final = (ProbDist.pointMass 0).prod (sndMarginal p.initial)) :
    bath.kT * Real.log 2 * condEntropy (counts n) ≤ p.heat := by
  have h := heat_ge_of_second_law p
  rw [after, shannonEntropy_prod, shannonEntropy_pointMass, zero_add, before] at h
  rw [condEntropy_eq_joint_sub_marginal _ hn]
  have hp : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  convert h using 1
  field_simp

/-- At one supply unit per thermal bit, the conditional floor still fits
at a slip in eighteen. This is a test of the floor, not attainability. -/
theorem room : condEntropy (counts 18) < 1 - 12 * (1/18 : ℝ) := by
  have h : condEntropy (counts 18) < (1:ℝ)/3 :=
    lt_of_not_ge (fun e => (show ¬ Certificate (counts 18) 3 1 by decide)
      ((certificate_iff_cond_entropy (counts 18) 3 1 (by decide) (by decide)).mpr e))
  linarith

set_option exponentiation.threshold 512 in
theorem excluded {bath : ThermalBath}
    (p : ThermodynamicProcess (Ω := Fin 2 × Fin 2) bath)
    (before : p.initial = empiricalJoint (counts 17) (by decide))
    (after : p.final = (ProbDist.pointMass 0).prod (sndMarginal p.initial)) :
    bath.kT * Real.log 2 * (1-12*(1/17:ℝ)) ≤ p.heat := by
  have h : (5:ℝ)/17 ≤ condEntropy (counts 17) :=
    (certificate_iff_cond_entropy (counts 17) 17 5 (by decide) (by decide)).mp (by decide)
  have hp := bath.kT_pos
  apply le_trans _ (reset 17 (by decide) p before after)
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

end Unification.Signalling.ContactHeat
