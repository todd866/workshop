import Unification.Signalling.EchoThreeWay

/-! A phase window whose binary movements have the three-way gate law. -/
namespace Unification.Signalling.EchoPhaseWindow
open EchoThreeWay

/-- Half turns measured in m units. The sum guard bounds the third rounding error. -/
theorem joint (a b d m : Int)
    (ha : -m < 4*a ∧ 4*a < m) (hs : -m < 4*(a+b) ∧ 4*(a+b) < m)
    (hd : -m ≤ 4*d ∧ 4*d ≤ m) :
    (-m < 2*b ∧ 2*b < m) ∧ (-m < 2*(d-a-b) ∧ 2*(d-a-b) < m) := by
  omega

theorem local_exact (a b m : Int)
    (ha : -m < 4*a ∧ 4*a < m) (hb : -m < 4*b ∧ 4*b < m) :
    -m < 2*(0-a-b) ∧ 2*(0-a-b) < m := by omega

theorem parity (x y z s k : Int) (h : x+y+z = s+2*k) :
    (x%2+y%2+z%2)%2 = s%2 := by omega

-- On a miss, codes 00, 10, 01, 11 give cells 2, 4, 4, 5.
def output (s : Bool) (j : Nat) : Nat :=
  let xy := j%4
  if j<4 then xy+4*((s.toNat + xy%2 + xy/2)%2)
  else ([2,4,4,5] : List Nat).getD xy 0

theorem decode : ∀ s : Bool,
    (List.range 8).map (fun i => ((List.range 16).map (output s)).count i) =
      slots s := by
  intro s
  cases s <;> decide

-- Score differences on a segment between the two laws, before the gate fee.
def margin (n wrong den : Nat) : Int :=
  n*((den-wrong : Int)*value true 21 + wrong*value false 21 -
     den*value false 9) - den*16*524288*900000000

theorem controls : 0 < margin 3 1 250 ∧ margin 39 1 4 < 0 ∧
    0 < margin 40 1 4 ∧ margin 44 251849 1000000 < 0 ∧
    0 < margin 45 251849 1000000 ∧
    2*43^2*250 < 1000^2 := by decide

end Unification.Signalling.EchoPhaseWindow
