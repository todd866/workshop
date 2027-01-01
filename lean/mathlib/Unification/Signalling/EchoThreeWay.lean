import Unification.Signalling.EchoCoupling
import Unification.CellBio.Origins.Triple

/-! A three-way change leaving all pair laws fixed. X and Y move the
resources. Z can toggle the same latch but has no direct score. -/
namespace Unification.Signalling.EchoThreeWay
open EchoContext

-- Cell order x + 2*y + 4*z. Sixteen equiprobable slots.
def slots (funded : Bool) : List Nat :=
  if funded then [0,1,4,0,7,3,0,1] else [1,0,3,1,6,4,1,0]

def law (b : Bool) : CellBio.Origins.Triple.Law := fun x y z =>
  (slots b).getD (x.toNat + 2*y.toNat + 4*z.toNat) 0

theorem same_pairs :
    (∀ x y : Bool,
      law false false x y + law false true x y = law true false x y + law true true x y ∧
      law false x false y + law false x true y = law true x false y + law true x true y ∧
      law false x y false + law false x y true = law true x y false + law true x y true) ∧
    law false false false false ≠ law true false false false := by decide

-- A type has three contact bits and two table entries. The contact
-- parity selects the entry. An entry of one selects reset.
def bit (x i : Nat) : Nat := x / 2^i % 2

def latch (t j : Nat) :=
  (bit t 0 * bit j 0 + bit t 1 * bit j 1 + bit t 2 * bit j 2) % 2

-- Type 21 monitors X and Z, and resets on disagreement.
def resets (b : Bool) (t : Nat) : Nat :=
  (List.range 8).foldl (fun a j =>
    a + (slots b).getD j 0 * bit t (3+latch t j)) 0

theorem balanced : resets false 21 = 8 ∧ resets true 21 = 8 := by decide

def charge (t : Nat) :=
  500000000 * (bit t 0 + bit t 1 + bit t 2 + (bit t 3 + bit t 4) % 2)

def gain (j : Nat) : Int :=
  4 * total (if j%4 = 0 then .near else if j%4 = 3 then .far else .middle) 1

-- Sixteen times the score times the inherited scale 524288.
def value (b : Bool) (t : Nat) : Int :=
  (List.range 8).foldl (fun a j =>
    a + ((slots b).getD j 0 : Int) * bit t (3+latch t j) * gain j) 0 -
    16 * 524288 * (charge t : Int)

theorem menu :
    (List.range 32).all (fun t =>
      if t = 21 then
        decide (value false t = -902283576*524288 ∧ value true t = 20994379464*524288)
      else if t = 9 ∨ t = 10 then
        decide (value false t = 15155280740*524288 ∧ value true t = 15155280740*524288)
      else
        decide (value false t < 15155280740*524288 ∧ value true t < 15155280740*524288))
    = true := by decide

theorem reuse (n : Int) (hn : 0 ≤ n) :
    16*900000000 < n*(20994379464-15155280740) ↔ 3 ≤ n := by omega

theorem funding (x d : Int) :
    16*900000000*d < 3*21896663040*(d-x) ↔ 356391*x < 278266*d := by omega

end Unification.Signalling.EchoThreeWay
