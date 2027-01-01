import Unification.Signalling.EchoSharedNoise

/-! Resolution and added variance of a single report for comparing two actions. -/
namespace Unification.Signalling.EchoContrast
open Lean.Grind Std EchoSharedNoise
variable {R : Type} [CommRing R]

theorem contrast (a b u x y m n : R) :
    score a b u x m - score a b u y n = a*((x-y)-a*(m-n)) := by
  unfold score
  grind

-- Any report with a decoder constant on two labels has equal expected scores
-- when the target switches between those labels, at fixed background.
theorem merge {common b x y : R} (h : x = y) :
    common+b*x = common+b*y := by rw [h]

theorem three (encode : Fin 3 → Bool) :
    encode 0 = encode 1 ∨ encode 0 = encode 2 ∨ encode 1 = encode 2 := by
  cases h : encode 0 <;> cases k : encode 1 <;> cases j : encode 2 <;> simp_all

-- Binary decoder with outputs l and h, conditional mass p on h, mean x.
theorem spread {l h p x : R} (mean : (1-p)*l+p*h = x) :
    (1-p)*(l-x)^2+p*(h-x)^2 = (x-l)*(h-x) := by grind

variable [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]

theorem best {l h x : R} (lo : l ≤ -1) (hi : 1 ≤ h)
    (a : -1 ≤ x) (b : x ≤ 1) :
    1-x^2 ≤ (x-l)*(h-x) := by
  have u := OrderedRing.mul_nonneg (show 0 ≤ -1-l by grind) (show 0 ≤ h-x by grind)
  have v := OrderedRing.mul_nonneg (show 0 ≤ x+1 by grind) (show 0 ≤ h-1 by grind)
  grind

end Unification.Signalling.EchoContrast
#print axioms Unification.Signalling.EchoContrast.best

namespace Unification.Signalling.EchoContrast

-- Input values 0, 1, 2 for second, neutral, first. The carry is a single bit.
def run : List (Fin 3) → Nat → Nat × Nat
  | [], c => (0,c)
  | x :: xs, c =>
    let y := c+x.val
    let tail := run xs (y%2)
    (y/2+tail.1,tail.2)

theorem binaryMessage (x : Fin 3) (c : Nat) (hc : c < 2) :
    (c+x.val)/2 < 2 := by omega

theorem carry (xs : List (Fin 3)) (c : Nat) (hc : c < 2) :
    2*(run xs c).1+(run xs c).2 = c+(xs.map Fin.val).sum ∧ (run xs c).2 < 2 := by
  induction xs generalizing c with
  | nil => simp [run, hc]
  | cons x xs ih =>
    have h := ih ((c+x.val)%2) (by omega)
    simp only [run, List.map_cons, List.sum_cons]
    omega

theorem exactDecision (xs : List (Fin 3)) (k : Nat) :
    (xs.map Fin.val).sum ≥ k ↔ (run xs (k%2)).1 ≥ (k+1)/2 := by
  have h := carry xs (k%2) (by omega)
  omega

end Unification.Signalling.EchoContrast
#print axioms Unification.Signalling.EchoContrast.exactDecision
