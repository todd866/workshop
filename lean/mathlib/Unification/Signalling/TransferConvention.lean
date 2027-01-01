import Unification.Signalling.TransferPayer

/-! Algebra for repeated rematching and robustness of a strict reply. -/
namespace Unification.Signalling.TransferConvention

-- x,y are normalised loose pools and u,v their masses.
-- The difference of unnormalised random pairs is linear in the
-- differences of loose endpoint masses and total loose mass.
theorem rematch (u v xi xj yi yj : Int) :
    u*xi*xj - v*yi*yj =
      (u*xi-v*yi)*yj + xi*(u*xj-v*yj) - (u-v)*xi*yj := by grind

-- If at most h mass changes its hold/release choice, both held
-- pairs and loose endpoints change by at most h in L1.
theorem policyError (held loose mass h : Nat)
    (hh : held ≤ h) (hl : loose ≤ h) (hm : mass ≤ h) :
    held + 2*loose + mass ≤ 4*h := by omega

-- 5/8 minimum pool mass, 7/32 payoff range.
theorem payoffError (d h err : Nat) (bound : 32*5*err ≤ 8*7*(d+h)) :
    20*err ≤ 7*(d+h) := by omega

-- The exact finite comparison in the checker supplies column bounds.
theorem constants : 8*268299 < 3*774400 ∧ 8*4797 < 3*12800 := by decide

-- Scale-free certificate. D is total variation to a reference
-- population, H is policy error mass, R is one-step reference drift.
theorem invariant (D H R next scale : Nat)
    (near : 500*D ≤ scale) (errors : 6000*H ≤ scale)
    (drift : 100000*R ≤ 61*scale)
    (step : 8*next ≤ 3*D + 16*H + 8*R) :
    500*next ≤ scale := by omega

theorem strict (D H B P scale : Nat) (positive : 0 < scale)
    (near : 500*D ≤ scale) (errors : 6000*H ≤ scale)
    (low : 940*scale ≤ 10000*P) (high : 10000*P ≤ 955*scale)
    (six : 20*9090*scale ≤ 20*100000*B + 7*100000*(D+H)) :
    16*P < 16*B + scale ∧
    (20*100000*B ≤ 20*9250*scale + 7*100000*(D+H) → B < P) ∧
    (20*9648*scale ≤ 20*100000*B + 7*100000*(D+H) → P < B) := by
  omega

theorem forever (D H : Nat → Nat) (R scale : Nat)
    (start : 500*D 0 ≤ scale) (errors : ∀ t, 6000*H t ≤ scale)
    (drift : 100000*R ≤ 61*scale)
    (step : ∀ t, 8*D (t+1) ≤ 3*D t + 16*H t + 8*R) (t : Nat) :
    500*D t ≤ scale := by
  induction t with
  | zero => exact start
  | succ t ih => exact invariant _ _ _ _ _ ih (errors t) drift (step t)

end Unification.Signalling.TransferConvention
