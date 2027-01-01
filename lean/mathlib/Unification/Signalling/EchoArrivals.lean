import Unification.Signalling.EchoFirstBirth

/-! Bounds on the mean time to the first combined birth. Clear all
denominators for each finite horizon. The surviving mass is s, its
accumulated sum is w and the surviving potential is v. -/
namespace Unification.Signalling.EchoArrivals

def drift (lo hi s v next : Int) : Prop :=
  lo*s ≤ v-next ∧ v-next ≤ hi*s

variable {lo hi : Int}

theorem add (s v k t w j : Int) (a : drift lo hi s v k)
    (b : drift lo hi t w j) : drift lo hi (s+t) (v+w) (k+j) := by
  simp only [drift, Int.mul_add] at *
  omega

theorem scale (s v k : Int) (n : Nat) (a : drift lo hi s v k) :
    drift lo hi (n*s) (n*v) (n*k) := by
  induction n with
  | zero => simp [drift]
  | succ n ih =>
    simpa only [Int.natCast_succ, Int.add_mul, Int.one_mul] using
      add _ _ _ _ _ _ ih a

theorem wait_bounds (s v w : Nat → Int) (n : Nat) (hw : w 0 = 0)
    (sum : ∀ t < n, w (t+1) = w t + s t)
    (step : ∀ t < n, drift lo hi (s t) (v t) (v (t+1))) :
    lo*w n ≤ v 0-v n ∧ v 0-v n ≤ hi*w n := by
  induction n with
  | zero => simp [hw]
  | succ n ih =>
    have prev := ih (fun t ht => sum t (by omega)) (fun t ht => step t (by omega))
    have last := step n (by omega)
    unfold drift at last
    rw [sum n (by omega), Int.mul_add, Int.mul_add]
    omega

-- Two batches with identical mean counts of each type differ only by
-- their within-batch cross product in the next expected potential.
theorem batch (b c k : Int) :
    2*((b+k)*(c+k)) - ((b+2*k)*c + b*(c+2*k)) = 2*(k*k) := by
  simp only [Int.add_mul, Int.mul_add, Int.mul_assoc, Int.mul_left_comm b 2]
  omega

end Unification.Signalling.EchoArrivals
