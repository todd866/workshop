import Unification.Signalling.EchoEstablishment

/-! A weighted population denominator for the excursions after a majority crossing. -/
namespace Unification.Signalling.EchoReturnBand
open EchoEntry

def weights : List Nat := [10000000, 10000000, 10000000, 10000000, 10000000, 10000000, 10000000, 10000000, 10000000, 107953798, 107953798, 33789785, 10000000, 10000000, 10000000, 10000000, 10000000, 10000000, 10000000, 10000000, 10000000, 16750867, 10000000, 10000000, 10000000, 10000000, 10000000, 10000000, 10000000, 10000000, 10000000, 10000000, 11743080, 10000000, 10000000, 10000000, 10000000, 10000000, 10000000, 10000000, 10000000, 51627426, 51627426, 29103109, 10000000, 10000000, 10000000, 10000000, 10000000, 10000000, 10000000, 10000000, 15536088, 0, 10000000, 10000000, 10672152, 10000000, 10000000, 10000000, 10000000, 10000000, 10000000, 10000000]

def test (i : Nat) : Bool :=
  let w := weights.getD i 0
  let p := fitness 3 53 false
  let h := fitness 3 21 true
  let a := fitness 3 i false
  let b := fitness 3 i true
  let inc := ([1,2,4,8,16,32] : List Nat).foldl (fun z k =>
    let j := i ^^^ k
    let u := weights.getD j 0
    z + if j=53 then max w u else u) 0
  let f := if i=21 then 9*a+11*b else 20*max a b
  let cost := if i<32 then 99 else 409
  decide ((i=53 ∨ 10000000 ≤ w) ∧ w ≤ 108000000 ∧ max a b ≤ h ∧ 2499*h ≤ 2500*min a b) &&
    (if i=53 then decide (w=0 ∧ a=b ∧ h*inc ≤ 600000*unit*16*64000000)
     else decide (599994*w*f + 20*h*inc + 20*600000*unit*16*cost*1000000 ≤
          20*599994*w*p ∧
       (i=21 → a ≤ b ∧ 9*(b-a)*w ≤ 20*unit*16*310000000)))

set_option maxHeartbeats 4000000 in
theorem rows : (List.range 64).all test = true := by decide

theorem margins :
    11*64 + 9*20 ≤ 9*99 ∧
    3*108*fitness 3 21 true ≤ 100*10000000*16*20000000 ∧
    1000000000*2000000*89^144 < 114^144 ∧
    1000000000*2000000*89^144 < (8*32)^144 := by decide

def rising (j : Nat) : Nat → Nat
  | 0 => 1
  | k+1 => rising j k * (j+k+1)

def falling (n j : Nat) : Nat → Nat
  | 0 => 1
  | k+1 => falling n j k * (n-(j+k))

/-- Iterating the adjacent binomial coefficient identity shifts the count by k. -/
theorem shift (n : Nat) (b : Nat → Nat)
    (step : ∀ j, b j * (n-j) = b (j+1) * (j+1)) (j k : Nat) :
    b j * falling n j k = b (j+k) * rising j k := by
  induction k with
  | zero => simp [falling, rising]
  | succ k ih =>
    simp only [falling, rising, ← Nat.mul_assoc]
    rw [ih, Nat.mul_right_comm, step, Nat.mul_right_comm]
    <;> rfl

end Unification.Signalling.EchoReturnBand
