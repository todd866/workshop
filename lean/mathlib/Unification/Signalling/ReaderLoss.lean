import Unification.Signalling.ReaderDuration

/-! Independent erasure between transfers versus independent output error. -/
namespace Unification.Signalling.ReaderLoss
open Lean.Grind Std
variable {R : Type} [CommRing R]

def update (p r s : R) := p+(1-p)*r*s

theorem decay (p r s z : R) (h : update p r z = z) :
    update p r s - z = (1-p)*r*(s-z) := by
  unfold update at *
  grind

/-- L times the probability of clearing is one. -/
theorem stationary {p r s L : R} (duration : L*(1-r) = 1)
    (h : update p r s = s) : (1+(L-1)*p)*s = L*p := by
  unfold update at h
  have e : L*r = L-1 := by grind
  have b : L*(p+(1-p)*r*s) = L*s := by rw [h]
  have := congrArg (fun z => z*((1-p)*s)) e
  grind

theorem contrast {p q x y L : R} (hp : (1+(L-1)*p)*x = L*p)
    (hq : (1+(L-1)*q)*y = L*q) :
    (1+(L-1)*p)*(1+(L-1)*q)*(y-x) = L*(q-p) := by
  have := congrArg (fun z => (1+(L-1)*p)*z) hq
  have := congrArg (fun z => (1+(L-1)*q)*z) hp
  grind

def flip (e x : R) := e*(1-x)+(1-e)*x

theorem readout (e x y u v : R) :
    (flip e y-flip e x)*(flip e v-flip e u) =
    (1-2*e)*(1-2*e)*((y-x)*(v-u)) := by
  unfold flip
  grind

def horner (x : R) : List R → R
  | [] => 0
  | a::as => a+x*horner x as

variable [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]

theorem monotone {x y : R} (hx : 0 ≤ x) (le : x ≤ y)
    (cs : List R) (pos : ∀ a ∈ cs, 0 < a) :
    0 ≤ horner x cs ∧ horner x cs ≤ horner y cs := by
  induction cs with
  | nil => simp only [horner]; grind
  | cons a cs ih =>
    have ha := pos a (by simp)
    have h := ih (by intro b hb; exact pos b (by simp [hb]))
    have := OrderedRing.mul_nonneg hx h.1
    have := OrderedRing.mul_le_mul_of_nonneg_left h.2 hx
    have := OrderedRing.mul_le_mul_of_nonneg_right le (show 0 ≤ horner y cs by grind)
    simp only [horner]
    grind

/-- After dividing a one-sign-change polynomial by the highest low power,
its positive tail grows and the magnitude of the negative part decreases. -/
theorem crossing {x y u v a : R} (hx : 0 < x) (lt : x < y)
    (hv : 0 ≤ v) (order : v ≤ u) (ha : 0 < a)
    (hi lo : List R) (ph : ∀ b ∈ hi, 0 < b) (pl : ∀ b ∈ lo, 0 < b) :
    x*horner x (a::hi)-horner u lo < y*horner y (a::hi)-horner v lo := by
  have h := monotone (x:=x) (y:=y) (by grind) (by grind) hi ph
  have l := monotone hv order lo pl
  have := OrderedRing.mul_nonneg (show 0 ≤ x by grind) h.1
  have := OrderedRing.mul_le_mul_of_nonneg_left h.2 (show 0 ≤ x by grind)
  have := OrderedRing.mul_le_mul_of_nonneg_right (show x ≤ y by grind)
    (show 0 ≤ horner y hi by grind)
  have := OrderedRing.mul_pos (show 0 < y-x by grind) (show 0 < a+x*horner x hi by grind)
  have := OrderedRing.mul_le_mul_of_nonneg_left
    (show x*horner x hi ≤ y*horner y hi by grind) (show 0 ≤ y by grind)
  simp only [horner]
  grind

end Unification.Signalling.ReaderLoss

#print axioms Unification.Signalling.ReaderLoss.stationary
#print axioms Unification.Signalling.ReaderLoss.crossing
