import Unification.Signalling.LocalRepair

/-! Reuse the four offset signs in a fresh phase round.
Each site flips only when both neighbouring constraints fail. -/
namespace Unification.Signalling.PhaseRoles
open ArrivalCycle CycleInheritance CycleExchange CaptureBond BondBudget

abbrev Flags := Bool × Bool × Bool × Bool

def turn (e : Flags) : Flags :=
  let (a,b,c,d) := e
  let f := fun x y z : Bool => xor y (xor (x && y) (y && z))
  (f d a b, f a b c, f b c d, f c d a)

def count (e : Flags) :=
  let (a,b,c,d) := e
  a.toNat + b.toNat + c.toNat + d.toNat

theorem phase (a b c d i j k l : Bool) :
    let (u,v,w,x) := ring a b c d i j k l
    ring (xor a (x && u)) (xor b (u && v)) (xor c (v && w)) (xor d (w && x))
      i j k l = turn (u,v,w,x) := by
  revert a b c d i j k l
  decide +kernel

theorem settle (a b c d : Bool) :
    let e := (a,b,c,d)
    turn (turn e) = turn e ∧ count (turn e) ≤ count e ∧
    ((xor (xor a b) (xor c d)) = true ↔ count (turn e) = 1) := by
  revert a b c d
  decide +kernel

def multiplicity (odd : Bool) (n : Nat) :=
  let bits := [false,true]
  let cases := bits.flatMap fun a => bits.flatMap fun b =>
    bits.flatMap fun c => bits.map fun d => (a,b,c,d)
  (cases.filter fun (a,b,c,d) =>
    (xor (xor a b) (xor c d) == odd) && (count (turn (a,b,c,d)) == n)).length

theorem classes :
    multiplicity true 1 = 8 ∧ multiplicity false 0 = 5 ∧
    multiplicity false 2 = 2 ∧ multiplicity false 4 = 1 := by decide +kernel

def keepOdd (s : Rat) := connected s s s 0
def keepEven (s : Rat) := (5/8)*hold s
def next (s p : Rat) :=
  (1+p*keepOdd s-(1-p)*(1-z)*keepEven s)/2

theorem cost_equal (s : Rat) : (5*(8*s)+2*(4*s)+0)/8 = 6*s := by grind

theorem slope (s p q : Rat) :
    next s p - next s q = (p-q)*(keepOdd s+(1-z)*keepEven s)/2 := by
  unfold next
  grind

def settled : Rat := 30682196562332275794469/30695706536597443666469

theorem witness :
    let s := reach (retry 14 1) 1
    next s settled = settled ∧
    184*mixed < (184-6*s)*weight settled ∧
    200*mixed < (200-6*s-1/2)*weight settled := by decide +kernel

/-- An excess d of odd over balanced groups requires at least
2d connected odd successors per group, each costing six attempts
in expectation per unit probability of connection. -/
theorem necessary (F cost d : Rat) (l : 0 ≤ d) (paid : 12*d ≤ cost)
    (wins : cost < F*(z*d)) : 12 < F*z := by
  apply Classical.byContradiction
  intro bad
  have := Rat.mul_nonneg (show 0 ≤ 12-F*z by grind) l
  grind

theorem required (p a b : Rat) (fixed : p = (1+a-b)/2) (nonneg : 0 ≤ b) :
    12*(p-1/2) ≤ 6*(a+b) := by grind

#print axioms phase
#print axioms witness
end Unification.Signalling.PhaseRoles
