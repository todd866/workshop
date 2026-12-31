import Unification.CellBio.Origins.Memory

/-! Across trials the endpoint law can change. The memory bit survives.
All masses have a common denominator. -/
namespace Unification.CellBio.Origins.Triple

/-- p, q are pre-update weights for the same state in the two environments.
r, s are post-update weights. Symmetric mixing retains their order when
the probability of staying is at least that of switching. -/
theorem inward (p q r s stay change : Nat)
    (hp : (stay+change)*p = stay*r + change*s)
    (hq : (stay+change)*q = stay*s + change*r)
    (hs : change ≤ stay) (hn : 0 < stay+change) (h : q < p) :
    p ≤ r ∧ s ≤ q := by
  have lt := Nat.mul_lt_mul_of_pos_left h hn
  have sr : s ≤ r := by
    by_cases ok : s ≤ r
    · exact ok
    have m := Nat.mul_le_mul_left stay (Nat.le_of_not_le ok)
    have j := Nat.mul_le_mul_left change (Nat.le_of_not_le ok)
    have := Nat.mul_le_mul_right (s-r) hs
    rw [Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib] at this
    omega
  constructor
  · apply Nat.le_of_mul_le_mul_left _ hn
    rw [hp, Nat.add_mul]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ sr) _
  · apply Nat.le_of_mul_le_mul_left _ hn
    rw [hq, Nat.add_mul]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ sr) _

theorem squeeze (p q n a c A C : Nat)
    (ha : 7*a ≤ 8*c) (hc : 7*C ≤ 8*A)
    (pos : 0 < A) (hp : p*A ≤ n*a) (hq : n*c ≤ q*C) :
    49*p ≤ 64*q := by
  apply Nat.le_of_mul_le_mul_right _ pos
  calc
    _ = 49*(p*A) := Nat.mul_assoc _ _ _
    _ ≤ 49*(n*a) := Nat.mul_le_mul_left _ hp
    _ = 7*n*(7*a) := by grind
    _ ≤ 7*n*(8*c) := Nat.mul_le_mul_left _ ha
    _ = 56*(n*c) := by grind
    _ ≤ 56*(q*C) := Nat.mul_le_mul_left _ hq
    _ = 8*q*(7*C) := by grind
    _ ≤ 8*q*(8*A) := Nat.mul_le_mul_left _ hc
    _ = 64*q*A := by grind

/-- A stationary bit cannot improve on majority even when the law changes.
D clears the update probabilities, n clears conditional state weights.
The update equations count incoming and outgoing mass. -/
theorem changing (g h : Gate) (f : Reader) (p q r s n D stay change : Nat)
    (hp : (stay+change)*p = stay*r + change*s)
    (hq : (stay+change)*q = stay*s + change*r)
    (hs : change ≤ stay) (hn : 0 < stay+change)
    (rp : D*r + p*(rate g 0 + rate h 0) = D*p + n*rate g 0)
    (sq : D*s + q*(rate g 468 + rate h 468) = D*q + n*rate g 468)
    (pos : 0 < rate g 0 + rate h 0) :
    credit (mix p q) f ≤ credit (mix p q) vote := by
  have a := (comparable g).1
  have b := (comparable g).2
  have c := Nat.add_le_add a (comparable h).1
  have d := Nat.add_le_add b (comparable h).2
  simp only [← Nat.left_distrib] at c d
  apply dominates _ _ _ (majority p q ?_ ?_)
  · by_cases lt : q < p
    · obtain ⟨pr,sq'⟩ := inward p q r s stay change hp hq hs hn lt
      have := Nat.mul_le_mul_left D pr
      have z := Nat.mul_le_mul_left D sq'
      exact squeeze p q n _ _ _ _ a d pos (by omega) (by omega)
    · omega
  · by_cases lt : p < q
    · obtain ⟨qs,rp'⟩ := inward q p s r stay change hq hp hs hn lt
      have := Nat.mul_le_mul_left D qs
      have z := Nat.mul_le_mul_left D rp'
      exact squeeze q p n _ _ _ _ b c (by omega) (by omega) (by omega)
    · omega

#print axioms inward
#print axioms squeeze
#print axioms changing
end Unification.CellBio.Origins.Triple
