import Mathlib

namespace ClockWinding

-- A gate consumes both inward permissions and returns both.
-- Use the two booleans as clockwise edge directions. A sink is (true,false).
def reverseEdges (p : Bool × Bool) := (!p.1, !p.2)
theorem undo (p : Bool × Bool) : reverseEdges (reverseEdges p) = p := by
  cases p; simp [reverseEdges]

theorem conserved : reverseEdges (true,false) = (false,true) := by rfl

-- Transport the index of a matched local event along a path.
def walk (s : List ℤ) (k : ℤ) := s.foldl (· + ·) k

theorem endpoint (s : List ℤ) (k : ℤ) : walk s k = k + s.sum := by
  induction s generalizing k with
  | nil => simp [walk]
  | cons a s ih =>
    change walk s (k+a) = _
    rw [ih, List.sum_cons, add_assoc]

theorem coherent (s : List ℤ) (k : ℤ) : walk s k = k ↔ s.sum = 0 := by
  rw [endpoint]; omega

-- A finite XOR cancelling every edge must be closed under forward transport.
theorem finite_obstruction (s : List ℤ) (T : Finset ℤ) (h : T.Nonempty)
    (hc : ∀ k ∈ T, walk s k ∈ T) : s.sum = 0 := by
  have a := Finset.le_max' T _ (hc _ (Finset.max'_mem T h))
  have b := Finset.min'_le T _ (hc _ (Finset.min'_mem T h))
  simp only [endpoint] at a b
  omega

-- Moving the origin at one site only redistributes offset.
theorem relabel (a b z : ℤ) : (a+z)+(b-z) = a+b := by omega

-- A single new fair bit makes any finite XOR unbiased.
theorem toggle (a b : Bool) : xor a (!b) = !(xor a b) := by decide +revert

-- Seeded path XOR includes a local drift at each vertex.
def response (a : Bool) : List (Bool × Bool) → Bool
  | [] => false
  | (b,d) :: t => xor (xor (xor a b) d) (response b t)

theorem path (a : Bool) (t : List (Bool × Bool)) :
    response a t = xor (xor a (t.foldl (fun _ p => p.1) a))
      (t.foldr (fun p z => xor p.2 z) false) := by
  induction t generalizing a with
  | nil => cases a <;> rfl
  | cons p t ih =>
    rcases p with ⟨b,d⟩
    rw [response, ih, List.foldl_cons, List.foldr_cons]
    generalize t.foldl (fun _ (p : Bool × Bool) => p.1) b = u
    generalize t.foldr (fun (p : Bool × Bool) z => xor p.2 z) false = v
    cases a <;> cases b <;> cases d <;> cases u <;> cases v <;> rfl

end ClockWinding

namespace ClockWinding

def offset (clockwise producer : Bool) : ℤ :=
  (if clockwise then 1 else 0) + (if producer then 1 else 0) - 1

theorem stable (a b : Bool) :
    offset true a + offset false b = offset false a + offset true b := by
  unfold offset; omega

theorem gap (a b : Bool) : -1 ≤ offset a b ∧ offset a b ≤ 1 := by
  unfold offset; split_ifs <;> omega

end ClockWinding
