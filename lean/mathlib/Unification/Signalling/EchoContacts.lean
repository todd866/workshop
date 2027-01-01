import Unification.Signalling.EchoTariff

/-! Five separate edits, no prescribed order. Use a common integer
denominator over the finite horizon being checked. -/
namespace Unification.Signalling.EchoContacts

-- x counts all payers, y the best payers, z the population.
-- e bounds the extra nonpayer return above the bound at 60%.
-- loss is the summed fitness deficit in millions of score units.
theorem deficit (x y z e loss : Int) (sub : y ≤ x) (pos : 0 < z)
    (small : 100*y ≤ 61*z)
    (extra : e ≤ 1774 * max (5*x - 3*z) 0)
    (budget : 5*loss ≥ 5*3600*(x-y)+5*870*(z-x)-e) :
    320*z ≤ loss := by
  omega

-- Compare the retained share to a 1 + 1/125000 growth factor.
-- Fitness is in quarter units. The common parent mass is suppressed.
theorem growth_rate :
    125000*99999*(70383747074673 : Int) >
      125001*100000*(70383747074673-4*320000000) := by decide

-- A large share may shrink, but the global fitness range prevents
-- a jump below 60%. In the central band the growth bound applies.
def step (z y next : Int) : Prop :=
  (100*y ≤ 61*z → 125001*y ≤ 125000*next) ∧
  (61*z < 100*y → 60*y ≤ 61*next)

theorem persist (z y next : Int) (_hz : 0 < z) (h : step z y next)
    (hy : 3*z ≤ 5*y) : 3*z ≤ 5*next := by
  unfold step at h
  omega

-- Until first passage, a block of 125000 steps at least doubles
-- its starting share. No exponentiation of a transition matrix.
theorem linear (z : Int) (y : Nat → Int) (n : Nat)
    (grow : ∀ i < n, step z (y i) (y (i+1)))
    (below : ∀ i < n, 100*y i ≤ 61*z)
    (pos : 0 ≤ y 0) :
    125000*y 0 + (n : Int)*y 0 ≤ 125000*y n ∧ y 0 ≤ y n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have prev := ih (fun i hi => grow i (by omega)) (fun i hi => below i (by omega))
    have last := (grow n (by omega)).1 (below n (by omega))
    rw [Int.natCast_succ, Int.add_mul, Int.one_mul]
    omega

theorem majority (z : Int) (y : Nat → Int) (hz : 0 < z)
    (seed : z ≤ 10^21*y 0)
    (grow : ∀ i, step z (y i) (y (i+1))) (n : Nat) (hn : 8750000 ≤ n) :
    3*z ≤ 5*y n := by
  apply Classical.byContradiction
  intro h
  have back : ∀ i ≤ n, 5*y i < 3*z := by
    intro i hi
    have forward : 3*z ≤ 5*y i → 3*z ≤ 5*y n := by
      intro start
      clear hn h
      induction hi with
      | refl => exact start
      | step _ ih => exact persist z _ _ hz (grow _) ih
    omega
  have blocks : ∀ k : Nat, k ≤ 70 → (2:Int)^k*y 0 ≤ y (125000*k) := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have prior := ih (by omega)
      have b := linear z (fun j => y (125000*k+j)) 125000
        (fun i _ => grow _) (fun i hi => by
          have := back (125000*k+i) (by omega)
          omega) (by
            have hy : 0 ≤ y 0 := by omega
            have : 0 ≤ (2:Int)^k*y 0 := Int.mul_nonneg (by exact Int.pow_nonneg (by decide)) hy
            simpa using Int.le_trans this prior)
      rw [Int.pow_succ, Int.mul_right_comm, Nat.mul_succ]
      simp only [Nat.add_zero] at b
      omega
  have last := blocks 70 (by decide)
  have hb := back 8750000 hn
  change 1180591620717411303424*y 0 ≤ y 8750000 at last
  omega

end Unification.Signalling.EchoContacts
