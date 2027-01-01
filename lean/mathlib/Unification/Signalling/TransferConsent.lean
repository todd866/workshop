import Unification.Signalling.TransferRation

/-! Bilateral offers before and after a claim is known. -/
namespace Unification.Signalling.TransferConsent
open TransferRation Lean.Grind Std

-- Two equally likely priority orders. Both offers are required.
def awards (b x y : Nat) (offer partner : Bool) : Nat :=
  if offer && partner then
    fits (2*b) x + fits (if y ≤ 2*b then 2*b-y else 2*b) x
  else 2*fits b x

def request (b x : Nat) : Bool := decide (b < x ∧ x ≤ 2*b)

theorem selective (b x y : Nat) (offer partner : Bool) :
    awards b x y offer partner ≤ awards b x y (request b x) partner := by
  cases offer <;> cases partner <;> simp [awards, fits, request] <;> grind

theorem tie (b x y : Nat) (hx : request b x = true) (hy : request b y = true) :
    awards b x y true true = 1 := by
  simp [request] at hx hy
  simp [awards, fits]
  grind

-- p is the private funding probability, m the share of middle claims.
-- g and h are the gains in like pairs. l is the displacement risk.
def early (p g h l c t f : Rat) := p + t*g + f*(h-l) - c
def late (p g h l c m t f : Rat) := p + t*(g+l) + f*h - c*m

theorem advantage (p g h l c m t f : Rat) :
    late p g h l c m t f - early p g h l c t f =
      (t+f)*l + c*(1-m) := by
  unfold late early
  grind

theorem onset (p g l c m f : Rat) (hm : 0 < m) :
    p < late p g (m*m/2) l c m 0 f ↔ 2*c < f*m := by
  unfold late
  have id : 2*(p+0*(g+l)+f*(m*m/2)-c*m-p) = m*(f*m-2*c) := by grind
  constructor
  · intro a
    refine Classical.byContradiction fun bad => ?_
    have := Rat.mul_nonneg (show 0 ≤ m by grind) (show 0 ≤ 2*c-f*m by grind)
    grind
  · intro a
    have := Rat.mul_pos hm (show 0 < f*m-2*c by grind)
    grind

theorem ceiling (p g h l c m t f : Rat) (hh : 0 ≤ h) (mix : t+f ≤ 1) :
    late p g h l c m t f - p ≤ h-c*m+t*(g+l-h) := by
  have := Rat.mul_nonneg hh (show 0 ≤ 1-(t+f) by grind)
  unfold late
  grind

-- In proportional selection the common normalisation cancels.
theorem contraction (a b u v nextA nextB mean scale : Rat)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (pos : 0 < mean)
    (low : nextA*mean = a*u) (high : nextB*mean = b*v) (gap : u ≤ scale*v) :
    nextA*b ≤ scale*nextB*a := by
  have ab := Rat.mul_nonneg ha hb
  have := Rat.mul_nonneg ab (show 0 ≤ scale*v-u by grind)
  have := congrArg (fun x => b*x) low
  have := congrArg (fun x => scale*a*x) high
  refine Classical.byContradiction fun bad => ?_
  have := Rat.mul_pos pos (show 0 < nextA*b-scale*nextB*a by grind)
  grind

end Unification.Signalling.TransferConsent
