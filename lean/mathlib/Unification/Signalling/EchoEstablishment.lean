import Unification.Signalling.EchoShelter

/-! A weighted population denominator for the first majority crossing. -/
namespace Unification.Signalling.EchoEstablishment
open EchoEntry

def weights : List Nat := [4133609, 4279467, 4286598, 2305360, 2640397, 2070931, 1936264, 1503223, 5544444, 90055270, 90630526, 28141547, 1149474, 1523194, 2657133, 1149063, 2648338, 1012366, 938091, 765263, 6264291, 13127697, 2770645, 3319228, 3609387, 3912520, 3919226, 2148285, 2405826, 1930216, 1803833, 1421328, 9605296, 7433321, 7434762, 5541993, 6930981, 5357440, 5332437, 4326384, 7563069, 42374650, 42500942, 23749855, 3257817, 2292249, 3285985, 3006732, 6937309, 2831622, 2812232, 2356457, 12752464, 10000000, 7167918, 4783308, 8686984, 6901046, 6902405, 5226293, 6434912, 5052316, 5028758, 4122849]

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
  let cost := if i<32 then 98 else 341
  decide (0 < w ∧ w ≤ unit ∧ max a b ≤ h ∧ 2499*h ≤ 2500*min a b) &&
    (if i=53 then decide (10*w=unit ∧ a=b ∧ h*inc ≤ 600000*unit*16*40000000)
     else decide (599994*w*f + 20*h*inc + 20*600000*unit*16*cost*1000000 ≤
          20*599994*w*p ∧
       (i=21 → a ≤ b ∧ 9*(b-a)*w ≤ 20*unit*16*243000000)))

set_option maxHeartbeats 4000000 in
theorem rows : (List.range 64).all test = true := by decide

theorem margin :
    11*40+20*22 ≤ 9*98 ∧
    fitness 3 21 true ≤ 2500000*16*22000000 ∧
    10000000*10001 ≤ 3*40000000000 ∧
    100000*1000000000 < 2^50 := by decide

def ramp (k j : Nat) : Nat := 2^k * (10000000+j)

theorem ramp_step (k j : Nat) :
    10000000 * ramp k (j+1) ≤ 10000001 * ramp k j := by
  unfold ramp
  rw [Nat.mul_left_comm 10000000, Nat.mul_left_comm 10000001]
  exact Nat.mul_le_mul_left _ (by omega)

theorem ramp_join (k : Nat) : ramp k 10000000 = ramp (k+1) 0 := by
  unfold ramp
  rw [Nat.pow_succ, Nat.mul_assoc]

end Unification.Signalling.EchoEstablishment
