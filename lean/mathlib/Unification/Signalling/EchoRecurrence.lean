import Unification.Signalling.EchoRegeneration

/-! One generation of voting in a finite panel. -/
namespace Unification.Signalling.EchoRecurrence
open Lean.Grind Std EchoRegeneration
variable {R : Type} [CommRing R]

-- Ordered triples, including or excluding repeated indices.
def repeated (n i squares : R) := i*(n^2-squares+i*n)
def distinct (n i squares : R) :=
  i*(i-1)*(n-2)+i*((n-1)*(n-2)-(squares-n)+2*(i-1))

theorem collision (n i squares : R) :
    repeated n i squares - distinct n i squares = (3*n-2)*i := by
  unfold repeated distinct
  grind

theorem gap (n i j squares : R) :
    repeated n i squares - repeated n j squares =
      (i-j)*(n^2-squares+n*(i+j)) := by unfold repeated; grind

-- d is the probability of three distinct indices. The initial panel is iid.
def scaled (r d b : R) := d*advance r b + (1-d)*5*r*b

theorem peak (r d b : R) :
    16*(scaled r d b - 5*b) =
      b*(r*(80+25*d)-80-r*d*(8*b-3)^2) := by unfold scaled advance; grind

theorem critical (n d r : R) (hd : n^2*d = (n-1)*(n-2)) (hr : 5*r = 4) :
    n^2*(r*(80+25*d)-80) = 4*(n^2-15*n+10) := by grind

theorem minimum (n : Nat) (h : 3 ≤ n) :
    15*n < n*n+10 ↔ 15 ≤ n := by
  by_cases e : 15 ≤ n
  · have z := Nat.mul_le_mul_right n e
    omega
  · have z := Nat.mul_le_mul_left n (show n ≤ 14 by omega)
    by_cases k : 10 ≤ n
    · omega
    · have y := Nat.mul_le_mul_left n (show n ≤ 9 by omega)
      omega

end Unification.Signalling.EchoRecurrence
#print axioms Unification.Signalling.EchoRecurrence.minimum
