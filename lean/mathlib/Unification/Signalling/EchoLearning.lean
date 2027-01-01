import Unification.Signalling.DefensiveEcho

/-! Identifying and replaying a sampled oscillation. -/
namespace Unification.Signalling.EchoLearning
open Lean.Grind Std
variable {R : Type} [CommRing R]

def predict (q x y : R) := q*y-x
def score (x y z w : R) := y*(x+z)+z*(y+w)
def weight (y z : R) := y^2+z^2

theorem identify {q x y z w : R} (h : z = predict q x y)
    (j : w = predict q y z) :
    score x y z w = weight y z * q := by
  unfold predict at h j
  unfold score weight
  grind

theorem silent {q x w : R} (h : 0 = predict q x 0)
    (j : w = predict q 0 0) : x = 0 ∧ w = 0 := by
  unfold predict at h j
  grind

theorem ambiguous :
    predict (0 : Int) 1 0 = predict 1 1 0 ∧
    predict (0 : Int) 0 (-1) ≠ predict 1 0 (-1) := by decide

def energy (q x y : R) := x^2+y^2-q*x*y

theorem positiveForm (q x y : R) :
    4*energy q x y = (2*x-q*y)^2 + (4-q^2)*y^2 := by
  unfold energy
  grind

-- After a silent observation, b weights replay of the whole predicted state.
theorem withdrawal (b q x y : R) :
    energy q (b*y) (b*predict q x y) = b^2*energy q x y := by
  unfold energy predict
  grind

theorem duration (q : R) (x y b : Nat → R)
    (hx : ∀ i, x (i+1) = b i*y i)
    (hy : ∀ i, y (i+1) = b i*predict q (x i) (y i))
    (g : Nat → R) (hg : g 0 = 1) (hs : ∀ i, g (i+1) = b i*g i) (n : Nat) :
    energy q (x n) (y n) =
      g n^2 * energy q (x 0) (y 0) := by
  induction n with
  | zero => rw [hg]; grind
  | succ n ih =>
    rw [hx n, hy n, withdrawal, ih, hs n]
    grind

-- Fixed recruitment does not require constant signal amplitude.
theorem persistentRecruitment (a q x y c m : R) (hc : 10*c = 9) (hm : 27*m = 25) :
    500*(DefensiveEcho.step c a m-m) = 0 ∧
    729*energy q (m*y) (m*predict q x y) = 625*energy q x y := by
  rw [DefensiveEcho.roots hc, withdrawal]
  have j : 729*m^2 = 625 := by grind
  grind

end Unification.Signalling.EchoLearning
#print axioms Unification.Signalling.EchoLearning.duration
#print axioms Unification.Signalling.EchoLearning.persistentRecruitment
