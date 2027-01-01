import Unification.Signalling.TransferReplay

/-! A five-round implementation of the receipt decision, in half-units. -/
namespace Unification.Signalling.TransferDiffusion

def rotate (k : Nat) (w : List Nat) := w.drop k ++ w.take k

def spread (w : List Nat) (k : Nat) :=
  List.zipWith (· + ·) w (List.zipWith (· + ·) (rotate k w) (rotate (22-k) w))

def kernel := [1,3,9,5,7].foldl spread (1 :: List.replicate 21 0)

theorem weights :
    kernel = List.replicate 11 11 ++ [12] ++ List.replicate 10 11 := by decide

-- The exceptional endpoint can hold any stock from two to six half-units.
theorem decision (total extra : Nat) (lo : 2 ≤ extra) (hi : extra ≤ 6) :
    895 ≤ 11*(2*total)+extra ↔ 41 ≤ total := by omega

theorem tolerance (total extra error : Int) (lo : 2 ≤ extra) (hi : extra ≤ 6)
    (a : -9 < error) (b : error < 9) :
    895 ≤ 11*(2*total)+extra+error ↔ 41 ≤ total := by omega

-- Moving one path from a larger multiplicity to a smaller one
-- decreases the sum of squares, and cannot increase the aligned reading.
theorem balance (x y a b : Int) (gap : y+2 ≤ x) (order : b ≤ a) :
    (x-1)*(x-1)+(y+1)*(y+1) < x*x+y*y ∧
    (x-1)*a+(y+1)*b ≤ x*a+y*b := by
  have eq : (x-1)*(x-1)+(y+1)*(y+1) = x*x+y*y-2*x+2*y+2 := by grind
  have e : (x-1)*a+(y+1)*b = x*a+y*b-a+b := by grind
  omega

-- Balanced path multiplicities with the two attainable witness stocks.
def paths (n i : Nat) := (3^n+i)/22
def low (i : Nat) := if i < 12 then 2 else if i < 14 then 4 else 6
def high (i : Nat) := if i < 8 then 6 else if i < 10 then 4 else if i < 12 then 3 else 2
def read (n : Nat) (stock : Nat → Nat) :=
  ((List.range 22).map fun i => paths n i * stock i).sum

theorem obstruction (n : Nat) (hn : n < 5) : read n high ≤ read n low := by
  have h : ∀ k : Fin 5, read k.val high ≤ read k.val low := by decide
  exact h ⟨n, hn⟩

end Unification.Signalling.TransferDiffusion
