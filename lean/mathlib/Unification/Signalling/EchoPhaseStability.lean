import Unification.Signalling.EchoPhaseBranches

/-! Algebra used by the local stability certificates. -/
namespace Unification.Signalling.EchoPhaseStability
open Lean.Grind Std

-- Differentiate the identity H F = G along two directions.
theorem second {R : Type} [CommRing R] (h f guv huv hu hv fu fv fuv : R)
    (product : guv = huv*f + hu*fv + hv*fu + h*fuv) :
    h*fuv = guv - huv*f - hu*fv - hv*fu := by grind

-- Row sum error budget for squaring a matrix with a perturbation.
theorem square {R : Type} [CommRing R] (a e : R) :
    (a+e)*(a+e) - a*a = (2*a+e)*e := by grind

theorem derivative_numbers :
    96*6+192*2 ≤ 960 ∧
    2*192*96 ≤ 36864 ∧
    2*960*100 ≤ 49*4000 ∧
    (2*36864+2*960*4000)*100 ≤ 49*10^10 ∧
    960*100 < 10^73 := by decide

-- Error bounds are in scaled integer units, for any 96 by 96 power.
theorem trace_gap (s e tr : Int) (hs : 0 < s)
    (h : 967*s < 10*(tr-96*e)) : 96*s + 96*e < tr := by omega

theorem norm_gap (s e n : Int) (hs : 0 < s)
    (h : 10000*(n+e) < 9996*s) : n+e < s := by omega

-- The edit graph has diameter at most six, with stays allowed.
def distance (i j : Nat) : Nat :=
  ([1,2,4,8,16] : List Nat).countP (fun b => (i ^^^ j) &&& b != 0) +
    (if i/32 = j/32 then 0 else 1)

theorem steps (i j : Nat) : distance i j ≤ 6 := by
  unfold distance
  have h := List.countP_le_length
    (l := ([1,2,4,8,16] : List Nat)) (p := fun b => (i ^^^ j) &&& b != 0)
  simp only [List.length_cons, List.length_nil] at h
  split <;> omega

end Unification.Signalling.EchoPhaseStability
