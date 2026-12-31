import Unification.CellBio.Origins.Changing

/-! A finite resource pool divided in proportion to correct decisions.
All comparisons use integer weights after clearing denominators. -/
namespace Unification.CellBio.Origins.Triple

/-- A switch cost paid after sharing. B is supply per member, A the
baseline score, G the extra score, C the cost per reader per trial.
Of N members, k carry the reader. Compare per-member net receipts. -/
def favoured (B A G C N k : Nat) : Prop :=
  B*N*A + C*(N*A+k*G) < B*N*(A+G)

theorem threshold (B A G C N k : Nat) :
    favoured B A G C N k ↔ C*(N*A+k*G) < B*N*G := by
  unfold favoured
  rw [Nat.left_distrib (B*N)]
  omega

theorem crowding (B A G C N i j : Nat) (h : i ≤ j)
    (wins : favoured B A G C N j) : favoured B A G C N i := by
  rw [threshold] at *
  exact Nat.lt_of_le_of_lt
    (Nat.mul_le_mul_left C (Nat.add_le_add_left (Nat.mul_le_mul_right G h) _)) wins

/-- At equality, any smaller positive fraction has an advantage and
any larger one a disadvantage, provided the reader gains and pays. -/
theorem restoring (B A G C N k i : Nat) (hg : 0 < G) (hc : 0 < C)
    (eq : C*(N*A+k*G) = B*N*G) :
    (favoured B A G C N i ↔ i < k) ∧
    (B*N*(A+G) < B*N*A + C*(N*A+i*G) ↔ k < i) := by
  rw [threshold, Nat.left_distrib (B*N) A G, ← eq]
  simp only [Nat.add_lt_add_iff_left, Nat.mul_lt_mul_left hc, Nat.mul_lt_mul_right hg, and_self]

/-- At a tie with the baseline, a competing reader with gain J and
cost E cannot invade if J*C ≤ G*E. -/
theorem excludes (B A G C N k J E : Nat) (hc : 0 < C)
    (eq : C*(N*A+k*G) = B*N*G) (eff : J*C ≤ G*E) :
    B*N*J ≤ E*(N*A+k*G) := by
  apply Nat.le_of_mul_le_mul_right _ hc
  calc
    _ = B*N*(J*C) := Nat.mul_assoc _ _ _
    _ ≤ B*N*(G*E) := Nat.mul_le_mul_left _ eff
    _ = B*N*G*E := (Nat.mul_assoc _ _ _).symm
    _ = _ := by rw [← eq]; grind

/-- If costs instead buy fewer claims on the pool, a common positive
conversion factor cannot reverse the ranking as the mixture changes. -/
theorem before (A G C factor : Nat) (pos : 0 < factor) :
    factor*A + factor*C < factor*(A+G) ↔ C < G := by
  rw [← Nat.left_distrib, Nat.mul_lt_mul_left pos, Nat.add_lt_add_iff_left]

/-- Convert an observation-level decision bound into a budget bound.
This applies directly to either bit state by the theorem changing. -/
theorem no_bit_premium (budget cost : Nat) (g h : Gate) (f : Reader) (p q r s n D stay change : Nat)
    (hp : (stay+change)*p = stay*r + change*s)
    (hq : (stay+change)*q = stay*s + change*r)
    (hs : change ≤ stay) (hn : 0 < stay+change)
    (rp : D*r + p*(rate g 0 + rate h 0) = D*p + n*rate g 0)
    (sq : D*s + q*(rate g 468 + rate h 468) = D*q + n*rate g 468)
    (pos : 0 < rate g 0 + rate h 0) :
    budget * credit (mix p q) f ≤ budget * credit (mix p q) vote + cost :=
  Nat.le_trans (Nat.mul_le_mul_left _ (changing g h f p q r s n D stay change
    hp hq hs hn rp sq pos)) (Nat.le_add_right _ _)

/-- The per-member pool shares add back to the original budget before
costs, with the common score denominator cleared. -/
theorem conservation (B A G k j : Nat) :
    k*(B*(k+j)*(A+G)) + j*(B*(k+j)*A) =
    B*(k+j)*((k+j)*A+k*G) := by grind

#print axioms conservation
#print axioms no_bit_premium
#print axioms threshold
#print axioms crowding
#print axioms restoring
#print axioms excludes
#print axioms before
end Unification.CellBio.Origins.Triple
