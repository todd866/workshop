import Unification.Signalling.SharedReserve

/-! Two driven modes with a common scalar input. The half-turn
mode needs only its real component. The sign convention on each
channel is supplied during calibration and used on fresh queries. -/
namespace Unification.Signalling.ResonantInput

abbrev Modes := Int × Int × Int

def kick (s : Modes) (f : Int) : Modes := (f-s.2.1,s.1,f-s.2.2)

theorem undo (s : Modes) (f : Int) :
    let t := kick s f
    (t.2.1,f-t.1,f-t.2.2) = s := by
  cases s with
  | mk x yz =>
    cases yz
    simp [kick]
    omega

def block (s : Modes) (a b d c : Int) : Modes :=
  kick (kick (kick (kick s (c+a+d)) (c+b-d)) (c-a+d)) (c-b-d)

theorem response (s : Modes) (a b d c : Int) :
    block s a b d c = (s.1-2*b,s.2.1-2*a,s.2.2-4*d) := by
  simp [block,kick]
  omega

theorem free_return (s : Modes) : block s 0 0 0 0 = s := by
  simp [response]

def train (a b d : Int) (base : Nat → Int) : Nat → Modes
  | 0 => (0,0,0)
  | n+1 => block (train a b d base n) a b d (base n)

theorem accumulate (a b d : Int) (base : Nat → Int) (n : Nat) :
    train a b d base n = (-2*n*b,-2*n*a,-4*n*d) := by
  induction n with
  | zero => simp [train]
  | succ n ih =>
    rw [train, response, ih]
    simp
    grind

/-- Multiply a fresh coded input by the stored signed amplitude. -/
theorem decode (a b d u v : Int) (base : Nat → Int) (n : Nat)
    (ha : a*a=1) (hd : d*d=1) :
    let s := train a b d base n
    (-s.2.1*(a*u),-s.2.2*(d*v)) = (2*n*u,4*n*v) := by
  rw [accumulate]
  simp
  grind

/-- Conditional on the enumerated accuracy ceiling: scores in eighths.
An input must cover 2.2 units from a six-unit reward per correct answer
above chance. -/
def pays (score : Int) : Prop := 88 < 30*(score-4)

theorem three_labels (x y : Int) (bound : x+y ≤ 14) :
    ¬ (pays x ∧ pays y) ∨ (x=7 ∧ y=7) := by
  unfold pays
  omega

theorem separate (x y : Int) (bound : x+y ≤ 14) (unequal : x ≠ y) :
    ¬ (pays x ∧ pays y) := by
  unfold pays
  omega

theorem single_sensor_blocked (s : Int) (h : s ≤ 1) :
    ¬ (4-s)*88000 < ReaderAcquisition.rowGain := by
  rw [SharedReserve.reuse_required]
  omega

theorem paired_purchase : 2*88 < 30*((6: Int)+8-8) := by decide

end Unification.Signalling.ResonantInput
