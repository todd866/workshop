import Unification.Signalling.WindowAction

/-! A ring of local phase comparisons, with one tick of carry-over.
A link offset reverses the sense of a comparison. -/
namespace Unification.Signalling.ArrivalCycle
open WindowAction ReaderCompetition

def ring (a b c d i j k l : Bool) :=
  (xor (xor a b) i, xor (xor b c) j, xor (xor c d) k, xor (xor d a) l)

/-- Given the first phase and three outputs, successive local equations
fix all remaining phases. The last output is forced. -/
theorem recover (a b c d i j k l u v w z : Bool) :
    ring a b c d i j k l = (u,v,w,z) ↔
      b = xor (xor a i) u ∧ c = xor (xor b j) v ∧ d = xor (xor c k) w ∧
      z = xor (xor (xor u v) w) (xor (xor i j) (xor k l)) := by
  revert a b c d i j k l u v w z
  decide +kernel

/-- With m idle opponents out of four, averaging over the visitor's
five possible queue positions gives exactly the equal share. -/
theorem queue (m : Nat) (hm : m ≤ 4) :
    let x : Rat := m
    (6/5)*(1+x/4+x*(x-1)/12+x*(x-1)*(x-2)/24+x*(x-1)*(x-2)*(x-3)/24)
      = 6/(5-x) := by
  have : m=0 ∨ m=1 ∨ m=2 ∨ m=3 ∨ m=4 := by omega
  rcases this with h|h|h|h|h <;> subst m <;> decide +kernel

/-- Conditional on no link firing now, each of the previous active
links must fail to persist. In the even case the previous weights
for zero, two and four activations are 1,6,1 out of eight. -/
def noneNow (odd : Bool) (h : Rat) : Rat :=
  if odd then 0 else (1+6*(1-h)^2+(1-h)^4)/64

def receipts (odd : Bool) (h : Rat) :=
  let a := (1-h/2)/2
  (6/5)*(1+a+a^2+a^3+noneNow odd h)

theorem difference (h : Rat) :
    cheap (receipts false h) - cheap (receipts true h) = (3/5)*noneNow false h := by
  simp only [cheap, receipts, noneNow, ite_true, Bool.false_eq_true, ite_false]
  grind

theorem decreasing (o : Bool) (h k : Rat) (_l : 0 ≤ h) (mid : h ≤ k) (u : k ≤ 1) :
    receipts o k ≤ receipts o h := by
  have powers (x y : Rat) (a : 0 ≤ x) (b : x ≤ y) : ∀ n : Nat, x^n ≤ y^n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have pos : 0 ≤ x^n := Rat.pow_nonneg a
      have s := Rat.mul_nonneg pos (show 0 ≤ y-x by grind)
      have t := Rat.mul_nonneg (show 0 ≤ y by grind) (show 0 ≤ y^n-x^n by grind)
      rw [Rat.pow_succ, Rat.pow_succ]
      grind
  have f := powers (1-k) (1-h) (by grind) (by grind)
  have g := powers ((1-k/2)/2) ((1-h/2)/2) (by grind) (by grind)
  have f2 := f 2
  have f4 := f 4
  have g2 := g 2
  have g3 := g 3
  unfold receipts noneNow
  split <;> grind

theorem controls :
    gain steady 0 < cheap (receipts true 0) ∧
    cheap (receipts false 1) < gain steady 0 ∧
    cheap (receipts true (3/10)) < gain steady 0 ∧
    gain steady 0 < cheap (receipts false (1/3)) := by decide +kernel

theorem interval (h : Rat) (l : 3/10 ≤ h) (u : h ≤ 1/3) :
    cheap (receipts true h) < gain steady 0 ∧
    gain steady 0 < cheap (receipts false h) := by
  have a := decreasing true (3/10) h (by decide +kernel) l (by grind)
  have b := decreasing false h (1/3) (by grind) u (by decide +kernel)
  have c := controls.2.2
  unfold cheap at *
  grind

#print axioms recover
#print axioms interval
end Unification.Signalling.ArrivalCycle
