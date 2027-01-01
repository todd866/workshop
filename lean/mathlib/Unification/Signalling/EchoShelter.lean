import Unification.Signalling.EchoLineage

/-! Bounds on competing types relative to the paying reader. -/
namespace Unification.Signalling.EchoShelter
open EchoEntry

def limits : List Nat := [228596, 326081, 299667, 136834, 209415, 945852, 105732, 106733, 429180, 8087732, 8097806, 2248702, 63617, 119962, 187583, 68081, 200743, 457866, 51531, 51956, 2870069, 53000000, 232223, 1562725, 199215, 297397, 274220, 127369, 190234, 885118, 98343, 100389, 161503, 169468, 133214, 91990, 191598, 1445963, 87269, 97085, 147411, 1348137, 1343128, 547063, 52773, 54214, 57750, 49063, 180372, 754308, 45373, 48572, 3452371, 100000000, 197067, 1301456, 145031, 155738, 123225, 86489, 176507, 1366037, 82035, 91680]

def test (i : Nat) : Bool :=
  let v := limits.getD i 0
  let p := fitness 3 53 false
  let h := fitness 3 21 true
  let a := fitness 3 i false
  let b := fitness 3 i true
  let B := (limits.drop 32).sum
  let inc := ([1,2,4,8,16,32] : List Nat).foldl
    (fun z k => z+limits.getD (i ^^^ k) 0) 0
  let den := if i=21 then 19*v+20*B else 1
  let num := if i=21 then 19*v*a+20*B*b else max a b
  decide (max a b ≤ h ∧ 2499*h ≤ 2500*min a b) &&
    (if i=53 then decide (v=unit ∧ a=b)
     else decide (40000 ≤ v ∧ v ≤ 53000000 ∧ (i=21 → a ≤ b) ∧ num ≤ p*den ∧
       19*v*599994*num + (v*600000*h + 20*h*inc + 20*600000*unit*80000000)*den
       ≤ 20*v*599994*p*den))

set_option maxHeartbeats 4000000 in
theorem rows_checked : (List.range 64).all test = true := by decide

theorem margins :
    509*limits.sum < 1000*unit ∧
    16*fitness 3 21 true < 10*20000000*80000000 ∧
    49*600000*fitness 3 21 true ≤ 50*599994*fitness 3 53 false ∧
    63*1000000000*1000 < 2^48 := by decide

theorem neutral :
    3*25*300000*1000 < 40000000000 ∧
    3*5 < 8*2 ∧ 3*300000 ≤ 900000 := by decide

end Unification.Signalling.EchoShelter
