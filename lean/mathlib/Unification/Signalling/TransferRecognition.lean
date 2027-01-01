import Unification.Signalling.TransferProvision

/-! Paid access to a duplicate detector. Scores scaled by 512 times pool size. -/
namespace Unification.Signalling.TransferRecognition
open Lean.Grind Std

-- t and f are alarm probabilities on duplicate and distinct draws.
def closed (k : Rat) := 384+480*(k-1)
def opened (k : Rat) := 420+441*(k-1)
def alarm (k t f : Rat) (buy : Bool) :=
  if buy then 420*t+441*(k-1)*f else 384*t+480*(k-1)*f

def score (k t f r h : Rat) (yes no : Bool) :=
  (1-r)*((1-h)*alarm k t f yes+alarm k (1-t) (1-f) no)

theorem baseline (k : Rat) (hk : 2 ≤ k) : opened k ≤ closed k := by
  unfold opened closed
  grind

theorem silence (k t f : Rat) (hk : 2 ≤ k) (ordered : f ≤ t) (ht : t ≤ 1) :
    36*(1-t) ≤ 39*(k-1)*(1-f) := by
  have := Rat.mul_nonneg (show 0 ≤ k-2 by grind) (show 0 ≤ 1-f by grind)
  grind

theorem best (k t f r h : Rat) (hr : r ≤ 1) (hh : h ≤ 1)
    (positive : 39*(k-1)*f ≤ 36*t) (negative : 36*(1-t) ≤ 39*(k-1)*(1-f))
    (yes no : Bool) : score k t f r h yes no ≤ score k t f r h true false := by
  have a : alarm k t f yes ≤ alarm k t f true := by
    cases yes <;> simp [alarm] <;> grind
  have b : alarm k (1-t) (1-f) no ≤ alarm k (1-t) (1-f) false := by
    cases no <;> simp [alarm] <;> grind
  have := Rat.mul_nonneg (show 0 ≤ 1-h by grind)
    (show 0 ≤ alarm k t f true-alarm k t f yes by grind)
  unfold score
  apply Rat.mul_le_mul_of_nonneg_left _ (by grind)
  grind

def intercept (t r h : Rat) := (1-r)*t*(36-420*h)-384*r
def slope (f r h : Rat) := (1-r)*f*(39+441*h)+480*r

theorem margin (k t f r h : Rat) :
    score k t f r h true false - closed k =
    intercept t r h - (k-1)*slope f r h := by
  simp [score, alarm, closed, intercept, slope]
  grind

theorem stop (k t f r h : Rat) (hr : 0 ≤ r) (rr : r ≤ 1)
    (hh : 0 ≤ h)
    (pos : 0 ≤ closed k) (hk : 0 ≤ k-1) (ht : 0 ≤ t) (hf : 0 ≤ f)
    (bar : intercept t r h ≤ (k-1)*slope f r h) (yes no : Bool)
    (neg : 36*(1-t) ≤ 39*(k-1)*(1-f)) :
    score k t f r h yes no ≤ closed k := by
  have b : alarm k (1-t) (1-f) no ≤ alarm k (1-t) (1-f) false := by
    cases no <;> simp [alarm] <;> grind
  have less : score k t f r h yes no ≤ score k t f r h yes false := by
    unfold score
    apply Rat.mul_le_mul_of_nonneg_left _ (by grind)
    grind
  cases yes
  · have x := Rat.mul_nonneg (show 0 ≤ 1-r by grind)
      (Rat.mul_nonneg hh (show 0 ≤ alarm k t f false by
        have := Rat.mul_nonneg hk hf
        simp [alarm]; grind))
    have := Rat.mul_nonneg hr pos
    simp [score, alarm, closed] at less x pos this ⊢
    grind
  · have := margin k t f r h
    grind

theorem triggered (k t h : Rat) (ht : 0 < t) :
    closed k < score k t 0 0 h true false ↔ h < 3/35 := by
  have id := margin k t 0 0 h
  unfold intercept slope at id
  constructor
  · intro good
    refine Classical.byContradiction fun bad => ?_
    have := Rat.mul_nonneg (show 0 ≤ t by grind) (show 0 ≤ 420*h-36 by grind)
    grind
  · intro price
    have := Rat.mul_pos ht (show 0 < 36-420*h by grind)
    grind

-- After the first two purchases, misses thin subsequent openings.
theorem drift (k inv t : Rat) (id : k*inv = 1) :
    t*inv*(k+1)^2+(1-t*inv)*k^2 = k^2+2*t+t*inv := by
  have := congrArg (fun w => t*w) id
  grind

end Unification.Signalling.TransferRecognition
