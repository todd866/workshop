import Unification.Signalling.EchoTriples

/-! A cyclic shear and the third-order part of a count reader. -/
namespace Unification.Signalling.EchoPhase
open Lean.Grind Std EchoTriples

def shear (m x y z d : Nat) := (z+x+y+d)%m

theorem undo (m x y z d : Nat) (hz : z < m) :
    (shear m x y z d + (m-(x+y+d)%m))%m = z := by
  have hm : 0 < m := by omega
  have h := Nat.mod_lt (x+y+d) hm
  unfold shear
  rw [show z+x+y+d = z+(x+y+d) by omega,
      Nat.add_mod z (x+y+d) m, Nat.mod_add_mod,
      Nat.mod_eq_of_lt hz, Nat.add_assoc, Nat.add_sub_of_le (Nat.le_of_lt h),
      Nat.add_mod_right, Nat.mod_eq_of_lt hz]

variable {R : Type} [CommRing R]

def read (f t a b c d : R) :=
  a*noneFail f t + 3*b*oneFail f t + 3*c*twoFail f t + d*t

theorem slope (f t u a b c d : R) :
    read f t a b c d - read f u a b c d = (t-u)*(d-3*c+3*b-a) := by
  unfold read noneFail oneFail twoFail
  grind

theorem even (f t u : R) :
    read f t 1 0 1 0 - read f u 1 0 1 0 = -4*(t-u) := by
  rw [slope]
  grind

theorem gate (m f : R) : (m*f)^3 = m^2*(m*f^3) := by grind

end Unification.Signalling.EchoPhase
#print axioms Unification.Signalling.EchoPhase.undo
