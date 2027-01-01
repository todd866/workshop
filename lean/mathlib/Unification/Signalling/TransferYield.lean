import Unification.Signalling.TransferPrecharge

/-! Joint resource capture at fixed observation count. -/
namespace Unification.Signalling.TransferYield
open TransferPrecharge Time

-- Lost half-units on one path. Supply is eight half-units per pair.
def missed (i j : Time) (a b c : Bool) :=
  8 - (income i j a b c + income j i a b c)

def counts (i j : Time) : Nat × Nat × Nat × Nat :=
  let g := missed i j
  (g false false false,
   g true false false + g false true false + g false false true,
   g true true false + g true false true + g false true true,
   g true true true)

theorem paths (i j : Time) : counts i j =
    match i,j with
    | early,early | late,late => (0,6,8,2)
    | middle,middle => (0,4,8,4)
    | middle,late | late,middle => (0,2,4,2)
    | _,_ => (0,2,2,0) := by
  cases i <;> cases j <;> decide

-- Multiply the random-pair advantage over middle by s/f, p=x/s.
def benefit (s x e m l : Int) :=
  3*s*e*m + (3*s+x)*e*l + (2*s+x)*m*l - x*(e+l)*(e+m+l)

theorem accounting (s x e m l : Int) :
    2*benefit s x e m l = 4*s*(e+m+l)^2 -
      ((4*s+2*x)*(e^2+l^2) + 4*s*m^2 + 2*(s+x)*(e*m+e*l) + 4*s*m*l) := by
  unfold benefit
  grind

def E (s x : Int) := 4*s*s+s*x-x*x
def M (s x : Int) := (s+x)*(3*s+x)
def L (s x : Int) := s*(3*s+x)

theorem valid (s x : Int) (hs : 0 < s) (hx : 0 ≤ x) (h : x ≤ s) :
    0 < E s x ∧ 0 < M s x ∧ 0 < L s x ∧
    E s x + M s x + L s x = 10*s*s+6*s*x := by
  unfold E M L
  have eq : 4*s*s+s*x-x*x = 4*s*s+(s-x)*x := by grind
  have := Int.mul_pos (show 0 < 4*s by omega) hs
  have := Int.mul_nonneg (show 0 ≤ s-x by omega) hx
  exact ⟨by omega, Int.mul_pos (by omega) (by omega),
    Int.mul_pos hs (by omega), by grind⟩

theorem regret (s x u v w : Int) (h : u+v+w = 0) :
    benefit s x (E s x) (M s x) (L s x) -
    benefit s x (E s x+u) (M s x+v) (L s x+w) =
      2*s*(u*u) + s*(v*v) + (s+x)*(w*w) := by
  rw [show w = -(u+v) by omega]
  unfold benefit E M L
  grind

-- Residual bound for a 5/8 contraction, then perturb both encounter
-- probabilities and the population. All variables use a common scale.
theorem certificate (d residual radius err : Int)
    (mix : 8*d ≤ 5*d + 8*(residual+3*radius))
    (capture : err ≤ 4*d + 12*radius) :
    3*err ≤ 32*residual + 132*radius := by omega

-- If k out of n readers have a given schedule, at least 2k-n
-- of their partners must have it too, when that number is positive.
theorem collisions (n k same : Nat) (h : k ≤ n) (cross : k-same ≤ n-k) :
    2*k-n ≤ same := by omega

theorem avoided (n k : Nat) (h : k ≤ n) :
    k*k = n*(2*k-n) + min k (n-k)*min k (n-k) := by
  by_cases small : 2*k ≤ n
  · rw [show 2*k-n = 0 by omega, show min k (n-k) = k by omega]
    simp
  · have hn : n = k+(n-k) := by omega
    have hm : k = (2*k-n)+(n-k) := by omega
    rw [show min k (n-k) = n-k by omega]
    grind

end Unification.Signalling.TransferYield
