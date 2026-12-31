import Unification.Signalling.CycleExchange

/-! Each group gets one successor. A captured packet can hold the
links together until replacement. A failed bond allows partial exchange. -/
namespace Unification.Signalling.CaptureBond
open CycleInheritance CycleExchange

def localStep (r p : Rat) :=
  p*(r+(1-r)/2)+(1-p)*(1-(1-z)*r)/2

def shuffled (r p : Rat) :=
  p*r*weight p + (1-r*weight p)/2

theorem same_stock (r p : Rat) :
    p*r+(1-p)*(1-z)*r = r*weight p := by
  unfold weight
  grind

theorem advantage (r p : Rat) :
    localStep r p - shuffled r p = r*z*p*(1-p) := by
  unfold localStep shuffled weight
  grind

theorem neutral (r : Rat) : shuffled r (1/2) = 1/2 := by
  unfold shuffled
  grind

theorem slope (r p q : Rat) :
    localStep r p - localStep r q = r*mixed*(p-q) := by
  unfold localStep mixed weight
  grind

def share (r : Rat) : Nat → Rat
  | 0 => 1/2
  | n+1 => localStep r (share r n)

theorem distance (r x : Rat) (fixed : localStep r x = x) (n : Nat) :
    share r n - x = (r*mixed)^n*(1/2-x) := by
  induction n with
  | zero => rw [share]; simp
  | succ n ih =>
    have a := slope r (share r n) x
    rw [share, Rat.pow_succ]
    rw [fixed, ih] at a
    grind

theorem boundary (r : Rat) :
    cut < localStep r cut ↔ 2*cut-1 < r*(cut-(1-cut)*(1-z)) := by
  unfold localStep
  grind

private theorem compare_step (a b c d : Rat) (h : a-b = d)
    (l : 0 ≤ d) (u : a ≤ c) : b ≤ c := by grind

private theorem compare_gain (a b c d k : Rat)
    (h : a-b = k*(c-d)) (l : 0 ≤ (1-k)*(c-d)) : a-c ≤ b-d := by grind

theorem blocked (r : Rat) (l : 0 ≤ r) (h : localStep r cut ≤ cut) (n : Nat) :
    share r n ≤ cut := by
  induction n with
  | zero => rw [share]; decide +kernel
  | succ n ih =>
    have b := Rat.mul_nonneg (Rat.mul_nonneg l (show 0 ≤ mixed by decide +kernel))
      (show 0 ≤ cut-share r n by grind)
    have a := slope r cut (share r n)
    rw [share]
    exact compare_step _ _ _ _ a b h

theorem gain_step (r p : Rat) (hi : r ≤ 1) (h : p ≤ cut) :
    localStep r cut - cut ≤ localStep r p - p := by
  have a := slope r cut p
  have u : 0 ≤ 1-r*mixed := by unfold mixed weight z; grind
  have t := Rat.mul_nonneg u (show 0 ≤ cut-p by grind)
  exact compare_gain _ _ _ _ _ a t

theorem margin (c p : Rat) :
    mixed < (1-c)*weight p ↔ c*weight p < z*(p-1/2) := by
  unfold mixed weight
  grind

def limit90 : Rat := 1016209/1656209

theorem example90 :
    localStep (9/10) limit90 = limit90 ∧
    share (9/10) 6 < cut ∧ cut < share (9/10) 7 ∧
    mixed < (1-7/1000)*weight limit90 ∧ (1-8/1000)*weight limit90 < mixed := by
  decide +kernel

/-- Four neighbouring contacts form a connected ring or a spanning
path when zero or one of the contacts fails. -/
def hold (s : Rat) := s^4 + 4*(1-s)*s^3

theorem contact_threshold :
    localStep (hold (4/5)) cut < cut ∧
    cut < localStep (hold (81/100)) cut := by decide +kernel

#print axioms distance
#print axioms blocked
#print axioms contact_threshold
end Unification.Signalling.CaptureBond
