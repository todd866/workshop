import Unification.Signalling.EchoRoles

/-! Limited voluntary support when a partner sees outcomes but cannot see effort. -/
namespace Unification.Signalling.EchoSupport
open Lean.Grind Std
variable {R : Type} [CommRing R]

-- Gain G to the holder, private deficit D to the corrector.
def score (G D P Q : R) := G*(P-Q)-D*P

theorem joint (G D : R) : EchoRoles.potential 1 (-D) G 1 0 + G = G-D := by
  unfold EchoRoles.potential
  grind

-- P and Q are probabilities of the payment event under repair and shirking.
-- t is the largest bonus the holder can credibly pay.
theorem surplus {G D P Q t δ : R} (cap : (1-δ+δ*P)*t = δ*G) :
    (1-δ+δ*P)*(t*(P-Q)-D) = δ*score G D P Q - (1-δ)*D := by
  have h := congrArg (fun z => z*(P-Q)) cap
  unfold score
  grind

variable [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] [DecidableLT R]

-- A list of (score, fraction of the maximum bonus).
def value : List (R × R) → R
  | [] => 0
  | (x,w)::xs => x*w + value xs

def available : List (R × R) → R
  | [] => 0
  | (x,_)::xs => (if 0 < x then x else 0) + available xs

theorem best (xs : List (R × R)) (h : ∀ a ∈ xs, 0 ≤ a.2 ∧ a.2 ≤ 1) :
    value xs ≤ available xs := by
  induction xs with
  | nil => simp [value, available]
  | cons a xs ih =>
    obtain ⟨x,w⟩ := a
    have hw : 0 ≤ w ∧ w ≤ 1 := h (x,w) (by simp)
    have tail := ih (fun a ha => h a (by simp [ha]))
    simp only [value, available]
    split
    · have p := OrderedRing.mul_nonneg (show 0 ≤ x by grind) (show 0 ≤ 1-w by grind)
      grind
    · have p := OrderedRing.mul_nonneg (show 0 ≤ -x by grind) hw.1
      grind

end Unification.Signalling.EchoSupport
#print axioms Unification.Signalling.EchoSupport.best
