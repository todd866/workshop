import Unification.Signalling.TransferPatterns

/-! A fixed repair order turns unilateral waiting costs into role separation. -/
namespace Unification.Signalling.TransferQueue

-- In a complete cycle a predecessor contributes one delay per joint request.
def delay (r : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => (if r = x then 58 else 29) + delay r xs

theorem cost (r : Nat) (xs : List Nat) :
    delay r xs = 29*xs.length + 29*xs.count r := by
  induction xs with
  | nil => simp [delay]
  | cons x xs ih =>
    by_cases h : r = x
    · subst x; simp [delay, ih]; omega
    simp [delay, ih, h, Ne.symm h]
    omega

theorem free (r : Nat) (xs : List Nat) :
    delay r xs = 29*xs.length ↔ r ∉ xs := by
  rw [cost, ← List.count_eq_zero]
  omega

theorem lower (r : Nat) (xs : List Nat) : 29*xs.length ≤ delay r xs := by
  rw [cost]
  omega

-- Costs are compared against the previous sweep. Keep the incumbent on ties.
def prior (state : Nat → Nat → Nat) (t i : Nat) :=
  (List.range i).map (state t)

def chooses (state : Nat → Nat → Nat) (t i : Nat) : Prop :=
  let xs := prior state t i
  (∀ r, r < 115 → delay (state (t+1) i) xs ≤ delay r xs) ∧
  (delay (state t i) xs ≤ delay (state (t+1) i) xs → state (t+1) i = state t i) ∧
  state t i < 115

theorem selected (state : Nat → Nat → Nat) (t i : Nat)
    (choice : chooses state t i) (vacancy : ∃ r, r < 115 ∧ r ∉ prior state t i) :
    state (t+1) i ∉ prior state t i := by
  obtain ⟨r,hr,h⟩ := vacancy
  have a := choice.1 r hr
  have b := (free r _).2 h
  have c := lower (state (t+1) i) (prior state t i)
  apply (free _ _).1
  omega

theorem covers (i : Nat) (xs : List Nat) (h : ∀ j, j < i → j ∈ xs) :
    i ≤ xs.length := by
  induction i generalizing xs with
  | zero => omega
  | succ i ih =>
    have m := h i (by omega)
    have a := ih (xs.erase i) (by
      intro j hj
      rw [List.mem_erase_of_ne (show j ≠ i by omega)]
      exact h j (by omega))
    rw [List.length_erase_of_mem m] at a
    have := List.length_pos_of_mem m
    omega

theorem vacancy (state : Nat → Nat → Nat) (t i : Nat) (hi : i < 115) :
    ∃ r, r < 115 ∧ r ∉ prior state t i := by
  refine Classical.byContradiction fun no => ?_
  have h := covers 115 (prior state t i) (by grind)
  simp [prior] at h
  omega

theorem stable (state : Nat → Nat → Nat)
    (choice : ∀ t i, i < 115 → chooses state t i)
    (i : Nat) (hi : i < 115) (t : Nat) (ht : i ≤ t) :
    state t i ∉ prior state t i ∧ state (t+1) i = state t i := by
  induction t generalizing i with
  | zero =>
    have h : i = 0 := by omega
    subst i
    refine ⟨by simp [prior], (choice 0 0 hi).2.1 ?_⟩
    simp [prior, delay]
  | succ t ih =>
    have eq : prior state (t+1) i = prior state t i := by
      unfold prior
      apply List.map_congr_left
      intro j hj
      have := List.mem_range.mp hj
      exact (ih j (by omega) (by omega)).2
    have h := selected state t i (choice t i hi) (vacancy state t i hi)
    rw [← eq] at h
    refine ⟨h, (choice (t+1) i hi).2.1 ?_⟩
    rw [(free _ _).2 h]
    exact lower _ _

theorem robust (x y a b : Nat) (gap : x+29 ≤ y)
    (up : a ≤ x+14) (down : y ≤ b+14) : a < b := by omega

theorem assigned (state : Nat → Nat → Nat)
    (choice : ∀ t i, i < 115 → chooses state t i)
    (t : Nat) (ht : 114 ≤ t) (i j : Nat) (hij : i < j) (hj : j < 115) :
    state t i ≠ state t j := by
  intro he
  apply (stable state choice j hj t (by omega)).1
  exact List.mem_map.mpr ⟨i, List.mem_range.mpr hij, he⟩

end Unification.Signalling.TransferQueue
