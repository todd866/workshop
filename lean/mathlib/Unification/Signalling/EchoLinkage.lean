import Unification.Signalling.EchoSponsor

/-! Inheritance from one or two parents. The rare calculation tracks
the coefficient of the product of two initially separate frequencies. -/
namespace Unification.Signalling.EchoLinkage
open Lean.Grind Std EchoSponsor

def baseline : Int := 2^44 - copy 1 0

theorem weights (c : Int) :
    2^44 - reset 1 0 = baseline - 225605619 ∧
    2^44 - payCopy 1 c = baseline + 778567680 - c ∧
    2^44 - offer 1 c = baseline + 1022633676 - c := by
  unfold baseline copy reset payCopy offer EchoGates.resetLoss EchoGates.copyLoss
  omega

-- Clearing the denominator of the split fraction n/d.
theorem rare_growth (n d c : Int) :
    d*baseline < (d-n)*(baseline + 1022633676 - c) ↔
    n*(baseline + 1022633676 - c) < d*(1022633676-c) := by
  simp only [Int.sub_mul, Int.mul_sub, Int.mul_add]
  omega

section Algebra
variable {R : Type} [CommRing R]

-- a,b,c,d are post-selection frequencies of neither, reset only,
-- payment only and both. Splitting samples two parents independently.
theorem mixing (a b c d r : R) (h : a+b+c+d=1) :
    (1-r)*d+r*(b+d)*(c+d) = d+r*(b*c-a*d) := by
  have h' : a = 1-b-c-d := by grind
  rw [h']
  grind

-- Expansion for equal small input frequency e. The three scaled
-- variables are the post-selection frequencies divided by e,e,e².
theorem source (e b c d r : R) :
    (1-r)*(e^2*d)+r*(e*b+e^2*d)*(e*c+e^2*d) =
      e^2*((1-r)*d+r*b*c) + e^3*r*d*(b+c+e*d) := by grind

-- u is the product of the two singleton growth factors,
-- v the double growth factor including retention.
def joint (r u v : R) : Nat → R
  | 0 => 0
  | n+1 => v*joint r u v n + r*u^(n+1)

theorem response (r u v : R) (n : Nat) :
    (v-u)*joint r u v n = r*u*(v^n-u^n) := by
  induction n with
  | zero => rw [joint]; grind
  | succ n ih =>
    rw [joint, Semiring.pow_succ, Semiring.pow_succ]
    grind

theorem no_assembly (u v : R) (n : Nat) : joint 0 u v n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [joint, ih]; grind

end Algebra
end Unification.Signalling.EchoLinkage
