import Unification.Signalling.DisplayOrder
import Unification.Signalling.CourtshipTransfer

/-! Separate candidate and chooser rules on the uniform noisy cube. -/
noncomputable section
namespace Unification.Signalling.ConventionEntry
open Unification.CubeFourier Unification.Signalling.DisplayOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def cross (r : ℝ) (f g : (ι → Bool) → ℝ) := E (fun x => g x * T r f x)

theorem candidate (r : ℝ) (f : (ι → Bool) → ℝ) (S : Finset ι) :
    cross r f (chi S) = r^S.card * fc f S := by
  rw [← fc_T]
  unfold cross fc
  simp only [mul_comm]

theorem chooser (r : ℝ) (g : (ι → Bool) → ℝ) (S : Finset ι) :
    cross r (chi S) g = r^S.card * fc g S := by
  unfold cross fc
  rw [← E_smul]
  simp only [T_chi, mul_left_comm]

theorem mismatch (r : ℝ) (S U : Finset ι) (h : S ≠ U) :
    cross r (chi S) (chi U) = 0 := by
  rw [candidate, fc_chi, ite_eq_right h, mul_zero]

theorem coefficient {f : (ι → Bool) → ℝ} (hf : IsBoolean f) (S : Finset ι) :
    fc f S ≤ 1 := by
  have h : fc f S ^ 2 ≤ 1 := by
    rw [← sum_fc_sq_of_isBoolean hf]
    exact Finset.single_le_sum (f := fun U => fc f U ^ 2)
      (fun i _ => sq_nonneg _) (Finset.mem_univ S)
  nlinarith [sq_nonneg (fc f S - 1)]

/-- The candidate wants agreement, whereas the chooser wants separation.
At a shared parity neither can improve its gross payoff alone. -/
theorem locked (S : Finset ι) (a b : ℝ) (hb : 0 ≤ b) (hab : b ≤ a)
    {f g : (ι → Bool) → ℝ} (hf : IsBoolean f) (hg : IsBoolean g) :
    cross a f (chi S) ≤ cross a (chi S) (chi S) ∧
    cross a (chi S) g - cross b (chi S) g ≤
    cross a (chi S) (chi S) - cross b (chi S) (chi S) := by
  constructor
  · rw [candidate,candidate,fc_chi,ite_eq_left rfl]
    exact mul_le_mul_of_nonneg_left (coefficient hf S) (pow_nonneg (hb.trans hab) _)
  · rw [chooser,chooser,chooser,chooser,fc_chi,ite_eq_left rfl,← sub_mul,← sub_mul]
    exact mul_le_mul_of_nonneg_left (coefficient hg S)
      (sub_nonneg.mpr (pow_le_pow_left₀ hb hab _))

/-- A fraction r of encounters is within the same convention. In the rest
the new convention has frequency p. G and H are gross matched rewards,
C is the extra cost of using the new convention. -/
theorem entry (r p G H C : ℝ) :
    (r+(1-r)*(1-p))*G + C < (r+(1-r)*p)*H ↔
    G+C-r*H < (1-r)*p*(G+H) := by
  constructor <;> intro h <;> linarith

theorem rare (r G H C : ℝ) :
    (r+(1-r)*(1-0))*G + C < (r+(1-r)*0)*H ↔ G+C < r*H := by
  ring_nf

/-- A basis demonstration makes the learned display agree pointwise,
even when the old display was a different parity. -/
theorem taught (b x y z : Bool) :
    CourtshipTransfer.infer (CourtshipTransfer.code b x y z) =
    CourtshipTransfer.code b x y z := by
  funext i j k
  exact CourtshipTransfer.transfer b x y z i j k

/-- Probability l of learning on a cross-convention encounter replaces
the same-convention fraction r by r+(1-r)l at rarity. -/
theorem teaching (r l G H C : ℝ) :
    G + C < (r+(1-r)*l)*H ↔ G + C - r*H < (1-r)*l*H := by
  constructor <;> intro h <;> linarith

theorem example_margin (C : ℝ) :
    score (4/5) (3/5) 0 1 + C < 4/5 * score (4/5) (3/5) 0 3 ↔
    C < 23/625 := by
  norm_num [score]
  constructor <;> intro h <;> linarith

/-- Only candidates with prior learning capacity respond to a new convention. -/
theorem readiness (p : ℝ) :
    score (4/5) (3/5) 0 1 < p*(4/5) * score (4/5) (3/5) 0 3 ↔
    125/148 < p := by
  norm_num [score]
  constructor <;> intro h <;> linarith

#print axioms readiness
#print axioms taught
#print axioms teaching
#print axioms example_margin
#print axioms candidate
#print axioms chooser
#print axioms mismatch
#print axioms coefficient
#print axioms locked
#print axioms entry
#print axioms rare
end Unification.Signalling.ConventionEntry
