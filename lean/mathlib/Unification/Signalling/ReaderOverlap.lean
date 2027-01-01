import Unification.Signalling.ReaderGroups

/-! Selection with common environmental paths and occasional duplicate observations. -/
namespace Unification.Signalling.ReaderOverlap
open Lean.Grind Std
variable {R : Type} [CommRing R]

def mix (c a b : R) := (1-c)*a+c*b

/-- Four times the marginal gain against unchanged candidate groups. -/
def gross (c a b d e : R) := mix c a b * mix c d e

theorem marginal (c a b x y u v : R) :
    mix c a b * (mix c y v - mix c x u) = gross c a b (y-x) (v-u) := by
  unfold gross mix
  grind

theorem duplicate (a b d : R) : gross 1 a b d 0 = 0 := by
  unfold gross mix
  grind

def slope (a b d e : R) := (a-b)*d+a*(d-e)

theorem difference (s t a b d e : R) :
    2*(gross s a b d e - gross t a b d e) =
    (t-s)*((2-s-t)*slope a b d e + (s+t)*(-slope b a e d)) := by
  unfold gross mix slope
  grind

variable [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]

theorem decreasing {s t a b d e : R} (hs : 0 ≤ s) (ht : t ≤ 1) (hst : s < t)
    (left : 0 < slope a b d e) (right : 0 ≤ -slope b a e d) :
    gross t a b d e < gross s a b d e := by
  have h := difference s t a b d e
  have p := OrderedRing.mul_pos (show 0 < 2-s-t by grind) left
  have q := OrderedRing.mul_nonneg (show 0 ≤ s+t by grind) right
  have r := OrderedRing.mul_pos (show 0 < t-s by grind)
    (show 0 < (2-s-t)*slope a b d e + (s+t)*(-slope b a e d) by grind)
  grind

end Unification.Signalling.ReaderOverlap
#print axioms Unification.Signalling.ReaderOverlap.decreasing
