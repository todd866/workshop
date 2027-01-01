import Unification.Signalling.TransferReplacement

/-! Common-scale integer certificates for concurrent selection and rematching. -/
namespace Unification.Signalling.TransferInstability

-- Moving census by z costs at most 4z in ordered-pair L1 before contraction.
theorem stationaryShift (gap z : Int) (hz : 0 ≤ z)
    (h : 8*gap ≤ 96*z + 5*(4*z+gap)) : gap ≤ 40*z := by omega

-- d and d' measure distance to the mixed census, e and e' pair errors.
-- m is the absolute census movement. A step against the local drift is small.
def potential (d e : Int) := 250*d-e

theorem progress (d d' e e' m : Int) (he : 0 ≤ e) (hm : 0 ≤ m)
    (track : 8*e' ≤ 5*e + 352*m)
    (direction : d+m ≤ d' ∨ (d ≤ d'+m ∧ 1000*m ≤ e)) :
    2*e + 25*m ≤ 25*(potential d' e' - potential d e) := by
  unfold potential
  omega

theorem noCross (d e m : Int) (h : 0 < potential d e)
    (small : 1000*m ≤ e) (hm : 0 ≤ m) : m < d := by
  unfold potential at h
  omega

theorem firstKick (m e : Int) (hm : 0 < m) (h : e ≤ 44*m) :
    0 < potential m e := by unfold potential; omega

theorem budget (v cost : Nat → Int) (step : ∀ n, cost n ≤ 25*(v (n+1)-v n))
    (n : Nat) :
    (List.range n |>.map cost).sum ≤ 25*(v n - v 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append]
    have := step n
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    omega

-- Three swaps EM, EL, ML. Units are 1/64 for schedule mass, 1/32 for pay.
theorem hiddenChange :
    3*13 - 7*17 + 5*16 = (0 : Int) ∧
    3*(-9) - 7*(-11) + 5*(-10) = (0 : Int) ∧
    3*12 - 7*14 + 5*10 = (-12 : Int) := by decide

end Unification.Signalling.TransferInstability
