import Unification.Signalling.FiniteRematch

/-! Equal patch output. Each parental class receives one place per family.
Transfers change bids within the patch and preserve their sum. -/
namespace Unification.Signalling.LocalContest

/-- r is the focal allocation. v and u are pre-transfer bids of the
focal family and each of its n neighbours. t is the focal net receipt. -/
def allocated (n v u t r : Rat) : Prop :=
  (v + n*u)*r = (n+1)*(v+t)

theorem balance {n v u t r : Rat} (h : allocated n v u t r) :
    (v+n*u)*(r-1) = n*(v-u)+(n+1)*t := by
  unfold allocated at h
  grind

theorem declines {n v u t r : Rat} (h : allocated n v u t r)
    (hn : 0 < n) (hp : 0 < v+n*u) (cost : v < u) (outflow : t ≤ 0) :
    r < 1 := by
  have := balance h
  have a := Rat.mul_pos hn (show 0 < u-v by grind)
  have b := Rat.mul_le_mul_of_nonneg_left outflow (show 0 ≤ n+1 by grind)
  apply Classical.byContradiction
  intro bad
  have c := Rat.mul_le_mul_of_nonneg_left (show 0 ≤ r-1 by grind) (show 0 ≤ v+n*u by grind)
  grind

theorem grows {n v u t r : Rat} (h : allocated n v u t r)
    (hn : 0 < n) (hp : 0 < v+n*u) (saved : u < v) (inflow : 0 ≤ t) :
    1 < r := by
  have := balance h
  have a := Rat.mul_pos hn (show 0 < v-u by grind)
  have b := Rat.mul_le_mul_of_nonneg_left inflow (show 0 ≤ n+1 by grind)
  apply Classical.byContradiction
  intro bad
  have c := Rat.mul_le_mul_of_nonneg_left (show r-1 ≤ 0 by grind) (show 0 ≤ v+n*u by grind)
  grind

/-- The same strict bound applies after any redistribution between classes.
Take k = 1 for decline or negate the entries and k for growth. -/
theorem mixture {a b c d x y k : Rat} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (pop : 0 < x+y) (odd : a+c < k) (even : b+d < k) :
    (a*x+b*y)+(c*x+d*y) < k*(x+y) := by
  have h := Rat.mul_le_mul_of_nonneg_left (show a+c ≤ k by grind) hx
  have j := Rat.mul_le_mul_of_nonneg_left (show b+d ≤ k by grind) hy
  by_cases z : x = 0
  · have := Rat.mul_pos (show 0 < y by grind) (show 0 < k-(b+d) by grind)
    grind
  · have := Rat.mul_pos (show 0 < x by grind) (show 0 < k-(a+c) by grind)
    grind

end Unification.Signalling.LocalContest

#print axioms Unification.Signalling.LocalContest.declines
#print axioms Unification.Signalling.LocalContest.grows
#print axioms Unification.Signalling.LocalContest.mixture
