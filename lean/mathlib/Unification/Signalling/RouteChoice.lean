import Unification.Signalling.ReaderCompetition

/-! Two successive independent signs exchange or preserve the occupied
window. Candidate policies are evaluated against a resident population. -/
namespace Unification.Signalling.RouteChoice
open ReaderStart ReaderCompetition ResonantInput RelativeInput

/-- A reader can choose the other window after any two delays. -/
theorem avoid (a b d u v c e : Int) (i j : Nat)
    (ha : a*a=1) (hb : b*b=1) (hd : d*d=1) (hu : u*u=1) (hv : v*v=1) :
    -(mark (waitTicks (block (0,0,0) a b d c) i) *
      mark (waitTicks (block (0,0,0) (a*u) b (d*v) e) j)) ≠ 256*u*v := by
  rw [relation a b d u v c e i j ha hb hd]
  have prod : u*v*(u*v)=1 := by grind
  grind

/-- Conditional on the sign a policy sees, the hidden sign is fair.
The two indicators sum to one. -/
theorem one_sign (choice seen : Int) (h : choice*choice=1) (k : seen*seen=1) :
    (if choice = seen then 1 else 0 : Nat) +
    (if choice = -seen then 1 else 0 : Nat) = 1 := by
  have a : choice = 1 ∨ choice = -1 := by
    have : (choice-1)*(choice+1)=0 := by grind
    rcases Int.mul_eq_zero.mp this with l | l <;> omega
  have b : seen = 1 ∨ seen = -1 := by
    have : (seen-1)*(seen+1)=0 := by grind
    rcases Int.mul_eq_zero.mp this with l | l <;> omega
  split <;> split <;> omega

/-- Fraction t of usual receipts on the unoccupied window.
Matching the occupied window means sharing with probability 2/3. -/
def simple (t : Rat) := (old (2/3) + (6*t-4))/2
def routed (t : Rat) := income steady*t - bill steady

theorem comparison (t : Rat) (h : t ≤ 1) :
    routed t < simple t := by
  have a := stationary.2.1
  have b := stationary.2.2
  unfold routed simple gain old at *
  rw [a] at *
  grind

theorem access (t s : Rat) :
    (0 < routed t ∧ simple s ≤ 0) ↔
      1011 < 1016*t ∧ 3*s ≤ 2 := by
  have a := stationary.2.1
  have b := stationary.2.2
  unfold routed simple gain old at *
  rw [a] at *
  grind

private theorem mix (x y p : Rat) (a : x < 0) (b : y < 0)
    (l : 0 ≤ p) (u : p ≤ 1) : p*x + (1-p)*y < 0 := by
  by_cases e : p = 0
  · grind
  · have d := Rat.mul_nonneg (show 0 ≤ 1-p by grind) (show 0 ≤ -y by grind)
    have f := Rat.mul_pos (show 0 < p by grind) (show 0 < -x by grind)
    grind

/-- The expensive reader cannot rescue itself by mixing the two
routes when the simple policy fails and access is equal. -/
theorem no_escape (t p : Rat) (h : t ≤ 1) (bad : simple t ≤ 0)
    (l : 0 ≤ p) (u : p ≤ 1) :
    p*routed t + (1-p)*gain steady (2/3) < 0 := by
  have a := comparison t h
  have b : gain steady (2/3) < 0 := by decide +kernel
  exact mix (routed t) _ _ (by grind) b l u

end Unification.Signalling.RouteChoice
