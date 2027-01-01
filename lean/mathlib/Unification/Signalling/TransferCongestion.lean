import Unification.Signalling.TransferRank

/-! Serial congestion improvements with unrestricted request sets. -/
namespace Unification.Signalling.TransferCongestion

-- Count each simultaneous pair twice.
def pairs (x : Int) := x * (x - 1)
def potential (xs : List Int) := (xs.map pairs).sum

-- A user leaving load a for load b saves a-1-b in doubled expected delay.
theorem saving (a b : Int) (rest : List Int) :
    potential (a :: b :: rest) =
    potential ((a-1) :: (b+1) :: rest) + 2*(a-1-b) := by
  simp [potential, pairs]
  grind

theorem bounds (xs : List Int) (lo hi : Int)
    (h : ∀ x ∈ xs, lo ≤ x ∧ x ≤ hi) :
    xs.length * lo ≤ xs.sum ∧ xs.sum ≤ xs.length * hi := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have a := h x (by simp)
    specialize ih (by grind)
    simp only [List.length_cons, Int.natCast_add, Int.natCast_one,
      Int.add_mul, Int.one_mul, List.sum_cons]
    omega

-- Every larger column contains a user absent from a smaller column.
theorem witness (xs ys : List Nat) (hx : xs.Nodup)
    (h : ys.length < xs.length) : ∃ i ∈ xs, i ∉ ys := by
  apply Classical.byContradiction
  intro no
  have sub : xs ⊆ ys := by
    intro i hi
    exact Classical.byContradiction fun n => no ⟨i, hi, n⟩
  suffices xs.length ≤ ys.length by omega
  clear no h
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    have m := sub (show x ∈ x :: xs by simp)
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp hx
    have l := ih (ys := ys.erase x) tail (by
      intro i hi
      have ne : i ≠ x := by grind
      rw [List.mem_erase_of_ne ne]
      exact sub (List.mem_cons_of_mem x hi))
    rw [List.length_erase_of_mem m] at l
    have := List.length_pos_of_mem m
    simp only [List.length_cons]
    omega

theorem balanced (xs : List Int) (n : xs.length = 116) (s : xs.sum = 6670)
    (quiet : ∀ a ∈ xs, ∀ b ∈ xs, a ≤ b+1) :
    ∀ a ∈ xs, a = 57 ∨ a = 58 := by
  intro a ha
  have h := bounds xs (a-1) (a+1) (by
    intro b hb
    have := quiet a ha b hb
    have := quiet b hb a ha
    omega)
  rw [n, s] at h
  omega

theorem atRest (xs : List Int) (h : ∀ a ∈ xs, a = 57 ∨ a = 58) :
    potential xs + 3306 * (xs.length : Int) = 114 * xs.sum := by
  induction xs with
  | nil => simp [potential]
  | cons x xs ih =>
    specialize ih (by grind)
    have a := h x (by simp)
    unfold potential at *
    simp only [List.map_cons, List.sum_cons, List.length_cons,
      Int.natCast_add, Int.natCast_one]
    rcases a with rfl | rfl <;> unfold pairs at * <;> omega

-- Pair independence gives 29 joint requests per unordered family pair.
theorem premium (xs : List Int) (n : xs.length = 116) (s : xs.sum = 6670)
    (quiet : ∀ a ∈ xs, ∀ b ∈ xs, a ≤ b+1) :
    115*114*29 = potential xs + 2*1653 := by
  have h := atRest xs (balanced xs n s quiet)
  rw [n, s] at h
  omega

theorem lower (xs : List Int) :
    114 * xs.sum ≤ potential xs + 3306 * (xs.length : Int) := by
  induction xs with
  | nil => simp [potential]
  | cons x xs ih =>
    have a : 114*x ≤ pairs x + 3306 := by
      unfold pairs
      by_cases h : x ≤ 57
      · have := Int.mul_nonneg (show 0 ≤ 57-x by omega) (show 0 ≤ 58-x by omega)
        grind
      · have := Int.mul_nonneg (show 0 ≤ x-57 by omega) (show 0 ≤ x-58 by omega)
        grind
    unfold potential at *
    simp only [List.map_cons, List.sum_cons, List.length_cons,
      Int.natCast_add, Int.natCast_one]
    omega

theorem limit (p : Nat → List Int) (k : Nat)
    (start : potential (p 0) = 115*114*29)
    (n : (p k).length = 116) (s : (p k).sum = 6670)
    (drop : ∀ i, i < k → potential (p (i+1)) + 2 ≤ potential (p i)) :
    k ≤ 1653 := by
  have h : ∀ j, j ≤ k → potential (p j) + 2*(j : Int) ≤ potential (p 0) := by
    intro j hj
    induction j with
    | zero => simp
    | succ j ih =>
      specialize ih (by omega)
      have := drop j hj
      omega
  have b := lower (p k)
  rw [n,s] at b
  specialize h k (by omega)
  omega

end Unification.Signalling.TransferCongestion
