import Unification.Signalling.CourtshipTransfer

/-! Ecology with a fixed count and nested binary refinements. Scores
are numbers of successful decisions among 64 equally likely cases. -/
namespace Unification.Signalling.AssociationSteps

theorem baseline :
    (∀ a b c d e : Bool, 4 * CourtshipTransfer.hits a b c d e ≤ 44) ∧
    4 * CourtshipTransfer.hits false true false false true = 44 := by
  constructor
  · intro a b c d e
    exact Nat.mul_le_mul_left 4 (CourtshipTransfer.count_bound.1 a b c d e)
  · rw [CourtshipTransfer.count_bound.2]

/-- At mean score M, a gain of b-a pays for an additional bit costing
u/v units of supply exactly when v*b > v*a + u*M. -/
def pays (u v a b M : Nat) : Prop := v*a + u*M < v*b

theorem throughout (u v a b : Nat) (hab : a ≤ b) :
    (∀ M : Nat, a ≤ M → M ≤ b → pays u v a b M) ↔ pays u v a b b := by
  constructor
  · exact fun h => h b hab (Nat.le_refl _)
  · intro h M _ hm
    exact Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_left u hm) _) h

def path (u v a b : Nat) : Prop :=
  pays u v 44 a a ∧ pays u v a b b ∧ pays u v b 64 64

/-- If one final bit can recover every observation, each earlier
record contains at most two words. A pair with common weight differs
in twice the number of ones unique to either member. -/
theorem pair_loss (shared left right : Nat)
    (same : shared + left = shared + right) : left + right = 2*left := by omega

theorem even_total (losses : List Nat) (h : ∀ n ∈ losses, 2 ∣ n) :
    2 ∣ losses.sum := by
  induction losses with
  | nil => simp
  | cons n ns ih =>
    rw [List.sum_cons]
    exact Nat.dvd_add (h n (by simp)) (ih fun m hm => h m (by simp [hm]))

/-- Even a hypothetical path with these integer scores cannot beat 3/28. -/
theorem ceiling (a b : Nat) (hb : 2 ∣ b) : ¬ path 3 28 a b := by
  unfold path pays
  omega

theorem witness (u v : Nat) : path u v 50 56 ↔ 28*u < 3*v := by
  unfold path pays
  omega

theorem greedy_stops : ¬ pays 1 10 52 56 52 := by unfold pays; omega

/-- Two competing populations with rational weights i,j. Common running
costs cancel and the heavier reader pays one extra unit at price u/v. -/
theorem mixed (u v a b i j : Nat) (hab : a ≤ b) (h : pays u v a b b)
    (n : 0 < i+j) : (i+j)*(v*a) + u*(i*a+j*b) < (i+j)*(v*b) := by
  have m : i*a+j*b ≤ (i+j)*b := by
    rw [Nat.add_mul]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left i hab) _
  apply Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_left u m) _)
  rw [Nat.mul_left_comm u, ← Nat.left_distrib]
  exact Nat.mul_lt_mul_of_pos_left h n

/-- A different two-bit code earning 61 can invade a population of
complete learners earning 64 at a cost of 1/10 per added bit. -/
theorem invasion : 10*64 < 10*61 + 64 := by decide

#print axioms baseline
#print axioms mixed
#print axioms throughout
#print axioms pair_loss
#print axioms even_total
#print axioms ceiling
#print axioms witness
#print axioms greedy_stops
#print axioms invasion
end Unification.Signalling.AssociationSteps
