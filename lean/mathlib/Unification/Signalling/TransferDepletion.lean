import Unification.Signalling.TransferHub

/-! A finite probe supply makes a duplicate cue vulnerable to other readers. -/
namespace Unification.Signalling.TransferDepletion
open Lean.Grind Std TransferHub

-- a,b are the probabilities another withdrawal still occupies each source.
def hit (a b : Rat) := (3/5)^2*(1+a)/2+(2/5)^2*(1+b)/2
def falseMass (a b : Rat) := (3/5)*(2/5)*(a+b)
def raw (a b : Rat) (alarm quiet : Bool) :=
  let d := hit a b
  let f := falseMass a b
  (19/20)*(if alarm then 420*d+441*f else 384*d+480*f) +
  (if quiet then 420*(13/25-d)+441*(12/25-f)
   else 384*(13/25-d)+480*(12/25-f))

def gain (a b : Rat) := 39/10-1494/125*a-3363/250*b

theorem isolated : raw 0 0 true false = listen (13/25) := by
  simp [raw, hit, falseMass, listen, skip]
  grind

theorem value (a b : Rat) : raw a b true false = skip (13/25)+gain a b := by
  simp [raw, hit, falseMass, skip, gain]
  grind

theorem alternatives (a b : Rat) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (alarm quiet : Bool) (other : (alarm,quiet) ≠ (true,false)) :
    raw a b alarm quiet ≤ skip (13/25) := by
  cases alarm <;> cases quiet <;> simp [raw, hit, falseMass, skip] at * <;> grind

-- Break-even fee after one quarter loss. A family declines on a tie.
theorem renewal (a b n r : Rat) (hn : 0 < n) (fee : 3*n*r = 1) :
    skip (13/25) < (1-r)*raw a b true false ↔
      skip (13/25) < (3*n-1)*gain a b := by
  rw [value]
  have id := congrArg (fun z => z*(skip (13/25)+gain a b)) fee
  constructor
  · intro h
    have := Rat.mul_pos hn (show 0 < (1-r)*(skip (13/25)+gain a b)-skip (13/25) by grind)
    grind
  · intro h
    refine Classical.byContradiction fun bad => ?_
    have := Rat.mul_nonneg (show 0 ≤ n by grind)
      (show 0 ≤ skip (13/25)-(1-r)*(skip (13/25)+gain a b) by grind)
    grind

-- Once gross gain is nonpositive, no larger cohort can revive the gross gain.
theorem crowd (a b u v : Rat) (ha : a ≤ 1) (hb : b ≤ 1) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    gain (a+(1-a)*u) (b+(1-b)*v) ≤ gain a b := by
  have := Rat.mul_nonneg (show 0 ≤ 1-a by grind) hu
  have := Rat.mul_nonneg (show 0 ≤ 1-b by grind) hv
  unfold gain
  grind

-- Assign distinct slots so that no other first contact can leave a trace.
theorem separated (n : Rat) (whole : n ≤ 37 ∨ 38 ≤ n) :
    skip (13/25) < (3*n-1)*gain 0 0 ↔ 38 ≤ n := by
  unfold skip gain
  grind

end Unification.Signalling.TransferDepletion
