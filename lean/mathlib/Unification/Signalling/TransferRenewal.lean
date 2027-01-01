import Unification.Signalling.TransferSeek

/-! A repair budget for destructive local observation. -/
namespace Unification.Signalling.TransferRenewal

-- Weight position by 12 and backlog by 14. A release from a mature
-- slot moves left and creates a job, a net increment of two.
inductive Site where
  | fresh | mature | wall

def first : Site → Int
  | .fresh => 3*(-12) + 15*12
  | .mature => 24*2 + 8*12
  | .wall => 15*12

-- Sum of squared increments after deducting c for prior service.
def second (c : Int) : Site → Int
  | .fresh => 3*(-12-c)^2 + 15*(12-c)^2 + 30*c^2
  | .mature => 24*(2-c)^2 + 8*(12-c)^2 + 16*c^2
  | .wall => 15*(12-c)^2 + 33*c^2

theorem drift (s : Site) : 48*3 ≤ first s := by cases s <;> decide

private theorem square (x : Int) : 0 ≤ x*x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

theorem noise (s : Site) (c : Int) : 48*17 ≤ second c s := by
  cases s <;> unfold second
  · have h := square (c-3)
    grind
  · have h := square (c-3)
    grind
  · have h := square (4*c-15)
    grind

-- Conditional change in the square of the weighted state, times 48.
def increment (s : Site) (c y : Int) :=
  2*y*(first s - 48*c) + second c s

theorem step (s : Site) (c y : Int) (hy : 0 ≤ y) :
    48*(2*y*(3-c)+17) ≤ increment s c y := by
  have := Int.mul_le_mul_of_nonneg_left (drift s) (show 0 ≤ 2*y by omega)
  have := noise s c
  unfold increment
  grind

-- Service is available with probability a/b. Its use may change the site.
theorem critical (s u : Site) (a b c y : Int) (hy : 0 ≤ y)
    (ha : 0 ≤ a) (hb : 14*a ≤ 3*b) (hc : c ≤ 14) :
    48*b*17 ≤ a*increment s c y + (b-a)*increment u 0 y := by
  have i := Int.mul_le_mul_of_nonneg_left (step s c y hy) ha
  have j := Int.mul_le_mul_of_nonneg_left (step u 0 y hy) (show 0 ≤ b-a by omega)
  have k := Int.mul_le_mul_of_nonneg_left hc ha
  have l := Int.mul_le_mul_of_nonneg_left (show a*c ≤ 3*b by omega) hy
  grind

-- Expected values through a finite horizon in common integer units.
theorem growth (v : Nat → Int) (scale : Int) (t : Nat)
    (h : ∀ i, i < t → v i + 17*scale ≤ v (i+1)) :
    v 0 + 17*scale*t ≤ v t := by
  induction t with
  | zero => simp
  | succ t ih =>
    specialize ih (by grind)
    have := h t (by omega)
    rw [Int.natCast_add, Int.natCast_one, Int.mul_add, Int.mul_one]
    omega

-- With both walls, blocked right moves can hide a repair deficit.
theorem ledger (fresh mature repairs left right dx dq : Int)
    (walk : 12*dx = 3*fresh - 4*mature + 12*(left-right))
    (queue : 2*dq = mature - 2*repairs) :
    12*dx + 14*dq = 3*(fresh+mature) - 14*repairs + 12*(left-right) := by omega

theorem deficit (fresh mature repairs left dx dq allowed : Int)
    (walk : 12*dx = 3*fresh - 4*mature + 12*left)
    (queue : 2*dq = mature - 2*repairs)
    (budget : repairs ≤ allowed) (wall : 0 ≤ left) :
    3*(fresh+mature) - 14*allowed ≤ 12*dx + 14*dq := by omega

-- If silence sends the reader right with probability a/b, the
-- wall-free balance depends on the movement rule. F and M are
-- the expected numbers of probes on fresh and mature sites.
theorem policy (a b f m repairs : Int)
    (flat : (15*a-b)*f = 8*(b-a)*m) (restored : 2*repairs = m) :
    14*(a+b)*repairs = (15*a-b)*(f+m) := by grind

end Unification.Signalling.TransferRenewal
