import Unification.Signalling.TransferSpillover

/-! A rare lineage with births during ongoing partnerships.
Multiply row values by common denominators before using these identities. -/
namespace Unification.Signalling.TransferReplacement

-- Survival of the focal reader and partner are independent.
theorem split (n s hold : Int) :
    s*s*hold + (s*n*n-s*s*hold) + (n-s)*n*n = n*n*n := by grind

-- Neutral role replacement renews the same type. At stationarity the
-- discounted value at birth equals the average resource return.
theorem renewal (value survivor mean newborn death : Int)
    (bellman : value = survivor + death*mean)
    (stationary : value = survivor + death*newborn)
    (hd : 0 < death) : mean = newborn := by
  exact Int.eq_of_mul_eq_mul_left (by omega : death ≠ 0) (by omega)

-- 'credit' is replacement probability times current reward.
-- Multiply the new weighted mass by the resident reproductive denominator.
theorem drift (old survivor credit resident newborn : Int)
    (bellman : old = survivor + credit) :
    resident*survivor + credit*newborn - resident*old =
      credit*(newborn-resident) := by
  rw [bellman]
  grind

theorem grows (old survivor credit resident newborn : Int)
    (bellman : old = survivor + credit) (hc : 0 < credit)
    (h : resident < newborn) :
    resident*old < resident*survivor + credit*newborn := by
  have := drift old survivor credit resident newborn bellman
  have := Int.mul_pos hc (show 0 < newborn-resident by omega)
  omega

theorem shrinks (old survivor credit resident newborn : Int)
    (bellman : old = survivor + credit) (hc : 0 < credit)
    (h : newborn < resident) :
    resident*survivor + credit*newborn < resident*old := by
  have hpos := Int.mul_pos hc (show 0 < resident-newborn by omega)
  have eq : resident*old - (resident*survivor + credit*newborn) =
      credit*(resident-newborn) := by rw [bellman]; grind
  omega

end Unification.Signalling.TransferReplacement
