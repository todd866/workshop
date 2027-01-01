import Unification.Signalling.EchoPhaseTurns

/-! Cross-multiplied bounds for the two invariant population regions. -/
namespace Unification.Signalling.EchoPhaseCycle
open EchoPhaseChoice EchoPhaseBranches

theorem controls :
    4*1000*million+1865*million < 1000*edge-46*span ∧
    1000*edge-46*span < 6000*million ∧
    6000*million < 49*span-1000*edge ∧
    49*span-1000*edge < 7000*million ∧
    span < 5000*million ∧
    1851000*million < 451*span ∧ 454*span < 1865000*million := by decide

-- Units of 10^-7 for mass and 10^-4 million for scores.
theorem high :
    530*19811000 < 27100000*395 ∧
    530*(200000+7*11000) < 9000000*17 ∧
    (525*9000000-5*10000000)*19*200000 >
      18650000*412*10*200000 + 2*530*11000*19*10000000 := by decide

theorem low :
    530*(200000+11000) < 8900000*100 ∧
    (9000000*10000000+2*530*11000)*500 < 525*10000000^2 ∧
    18510000*500*10000 >
      (5*10000+530*(100+11000))*10021100 := by decide

theorem deadlines :
    2000000000^6 < 2^186 ∧
    3*20000000 > 53000000 ∧
    100*2^186 < 2^200 ∧
    525*1000000000 > 901*10*53000000 ∧
    6 + (200+50+50)*20000000 = 6000000006 := by decide

theorem affine_barrier (x y k a b c : Nat)
    (h : b*y ≤ a*x+c) (hx : x ≤ k) (hk : a*k+c < b*k) : y < k := by
  have h₁ := Nat.mul_le_mul_left a hx
  apply Nat.lt_of_not_ge
  intro h₂
  have h₃ := Nat.mul_le_mul_left b h₂
  omega

end Unification.Signalling.EchoPhaseCycle
