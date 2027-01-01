import Unification.Signalling.EchoThreeWay

/-! Mutation and selection on the three-way reader. The table entries
are upper ratios to the reference class, in units of 10⁻⁸. -/
namespace Unification.Signalling.EchoEntry
open EchoThreeWay

def box1 : List Nat := [256323,2089261,2086629,437920,16365,135546,52468,12003,3798760,100000000,100000000,24422405,52723,738420,1301043,205392,17948,73582,29593,6851,293258,6000000,12739,157680,214016,1909892,1907586,404615,13844,124208,46478,10800,8467,69962,69848,14376,590,5999,1607,402,127292,3407059,3407424,802713,1592,19509,30545,6632,638,3346,987,228,12562,350238,449,4844,7078,64018,63917,13284,504,5558,1415,362]
def box2 : List Nat := [253753,2081316,2076799,426357,21556,196828,52282,13777,3782781,100000000,100000000,23777433,52521,737994,1297013,200032,22432,102899,29498,7533,487892,10000000,19259,261860,212097,1903321,1899365,393939,18540,181572,46337,12451,17267,144431,142909,28435,4032,64771,3268,1839,260643,7007560,7008732,1586333,3230,39751,59729,13068,3729,34519,2053,882,147650,4858514,3797,56934,14467,132224,130859,26276,3622,61040,2879,1684]
def box3 : List Nat := [3872,21484,244,854,55755,682952,2184,21694,1011,43144,4400,4658,1040,9949,127,434,48630,329687,918,9008,2074994,45000000,68320,1131294,3193,18882,205,741,50322,639501,1948,20094,3884,32728,144,911,72128,1289848,2227,25999,306,10142,498,830,1198,12938,48,454,61949,673960,989,10618,3055391,100000000,73559,1160428,3315,29360,120,796,66019,1219115,2006,24099]

def unit : Nat := 100000000

def fitness (n i : Nat) (paid : Bool) : Nat :=
  let s := value (paid || decide (32 ≤ i)) (i%32) / 524288
  (n*(16*2^44+s) - (if 32 ≤ i then 16*900000000 else 0) : Int).toNat

def reference (n i : Nat) : Bool :=
  if n = 3 then i == 53 else i == 9 || i == 10

def row (n : Nat) (v : List Nat) (i : Nat) : Bool :=
  let w := v.getD i 0
  let P := fitness n (if n=3 then 53 else 9) false
  let F := P+16*900000000
  let a := fitness n i false
  let b := fitness n i true
  let B := (v.drop 32).sum
  let inc := ([1,2,4,8,16,32] : List Nat).foldl (fun z k => z+v.getD (i ^^^ k) 0) 0
  let den := if i=21 then w+B else 1
  let num := if i=21 then w*a+B*b else max a b
  decide (0 < w ∧ F < 2*min a b ∧ max a b ≤ F) &&
    (if reference n i then decide (w=unit ∧ a=P ∧ b=P)
     else decide ((i=21 → a ≤ b) ∧
       1000000*(599994*w*num + F*inc*den) ≤ 999999*599994*w*P*den))

set_option maxHeartbeats 4000000 in
theorem rows :
    (List.range 64).all (row 1 box1) = true ∧
    (List.range 64).all (row 2 box2) = true ∧
    (List.range 64).all (row 3 box3) = true := by decide

theorem shares :
    92*(box1.drop 32).sum < 8*unit ∧
    82*(box2.drop 32).sum < 18*unit ∧
    63*box3.sum < 100*unit ∧ unit*1200000^6 < 2^150 := by decide

-- The increasing product z*b/(b+z) is the feedback term.
open Lean.Grind Std
theorem feedback {R : Type} [CommRing R] (b z w : R) :
    w*b*(b+z)-z*b*(b+w) = b^2*(w-z) := by grind

-- Reverse a putative run ending outside the box. Until the initial
-- condition is reached, the envelope must double every million steps.
theorem deadline (x : Nat → Nat) (d : Nat) (initial : x 0 ≤ unit*1200000^6*d)
    (step : ∀ i, 1000000*x (i+1) ≤ max (1000000*d) (999999*x i))
    (n : Nat) (hn : 150000000 ≤ n) : x n ≤ d := by
  apply Classical.byContradiction
  intro h
  have back : ∀ i ≤ n, d < x i := by
    intro i hi
    clear hn
    induction hi with
    | refl => omega
    | @step m le ih =>
      apply ih
      have last := step m
      change 1000000*x m.succ ≤ max (1000000*d) (999999*x m) at last
      omega
  have block : ∀ j ≤ n-1000000, 2*x (j+1000000) ≤ x j := by
    intro j hj
    have b := EchoBands.double (fun k => x (j+1000000-k)) 1000000 (by
      intro i hi
      have last := step (j+1000000-(i+1))
      rw [show j+1000000-(i+1)+1=j+1000000-i by omega] at last
      have := back (j+1000000-i) (by omega)
      omega) (by decide)
    simpa using b
  have chain : ∀ k : Nat, k ≤ 150 → 2^k*x (1000000*k) ≤ x 0 := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have b := block (1000000*k) (by omega)
      rw [Nat.pow_succ, Nat.mul_assoc, Nat.mul_succ]
      exact Nat.le_trans (Nat.mul_le_mul_left _ b) (ih (by omega))
  have endpt := chain 150 (by decide)
  have hi := back 150000000 hn

  have gap := Nat.mul_lt_mul_of_pos_right shares.2.2.2 (show 0 < x 150000000 by omega)
  have low := Nat.mul_le_mul_left (unit*1200000^6) (show d ≤ x 150000000 by omega)
  exact (Nat.not_lt_of_ge (Nat.le_trans endpt (Nat.le_trans initial low))) gap

end Unification.Signalling.EchoEntry
