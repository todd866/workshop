import Unification.Signalling.TransferDiffusion

/-! Price and dispersion certificates for exchangeable inputs. -/
namespace Unification.Signalling.TransferGradient

-- The previous reader kernel has one extra path at the opposite member.
theorem selected :
    TransferDiffusion.kernel =
      List.replicate 11 11 ++ [12] ++ List.replicate 10 11 :=
  TransferDiffusion.weights

-- After clearing the covariance denominator, m is sum of squares of
-- multiplicities, t the total multiplicity, and v the marginal variance.
theorem dispersion (m t v : Int) :
    21*m*v - (t*t-m)*v = (22*m-t*t)*v := by grind

-- Exact excess over the balanced integer bound for a single weight.
theorem excess (w q : Int) :
    w*w - (2*q+1)*w + q*(q+1) = (w-q)*(w-q-1) ∧
    0 ≤ (w-q)*(w-q-1) := by
  constructor
  · grind
  · by_cases h : w ≤ q
    · have hp := Int.mul_nonneg (show 0 ≤ q-w by omega) (show 0 ≤ q+1-w by omega)
      have eq : (w-q)*(w-q-1) = (q-w)*(q+1-w) := by grind
      omega
    · exact Int.mul_nonneg (by omega) (by omega)

def floorCost : Nat → Nat
  | 0 => 11160261
  | 1 => 3365793
  | 2 => 767637
  | 3 => 61965
  | 4 => 8505
  | 5 => 189
  | 6 => 57
  | _ => 0

-- Price is p/s in units of one over 21*9^6.
theorem optimum (n p s : Nat) (_hs : 0 < s) (lo : 132*s < p)
    (hi : p < 8316*s) (hn : n ≠ 5) :
    189*s+5*p < floorCost n*s+n*p := by
  by_cases big : 7 ≤ n
  · have := Nat.mul_le_mul_right p big
    omega
  · match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 => simp [floorCost] <;> omega
    | _+7 => omega

theorem interval (p s : Nat) :
    (189*s+5*p < 8505*s+4*p ∧ 189*s+5*p < 57*s+6*p) ↔
      132*s < p ∧ p < 8316*s := by omega

end Unification.Signalling.TransferGradient
