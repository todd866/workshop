import Mathlib.Data.Fin.Basic
import Mathlib.Tactic.ByContra

/-! Local repair of a pair of triangles. The model reduction and
    finite reserve enumeration are in KIT_REPAIR.md and kit_repair.py. -/
namespace KitRepair

abbrev T := Fin 3

def gap (a b : T) : ℤ := if b = a then 0 else if b = a+1 then 1 else -1
def wind (a b c d : T) := gap a b + gap b d + gap d c + gap c a
def step (f a b c d : T) := if d ≠ b then d-b else if c ≠ a then c-a else f

-- c and d already include the current offset on this edge.
set_option maxHeartbeats 2200000 in
theorem unwind : ∀ a b c d f : T, f ≠ 0 → wind a b c d ≠ 0 →
    let s := step f a b c d
    s ≠ 0 ∧ wind a b (c+s) (d+s) = 0 := by decide

-- Exposed gaps incident to a legal forward mover cannot wrap.
theorem nowrap : ∀ a b : T, gap a b ≥ 0 →
    gap (a+1) b = gap a b - 1 ∧ gap b (a+1) = gap b a + 1 := by decide

-- At a mutual veto, let a and d be the next sites in the two loops.
theorem level (a b c d : ℤ) (ha : a ≤ b) (hd : d ≤ c)
    (hb : b ≤ d) (hc : c ≤ a) : a = b ∧ b = c ∧ c = d := by omega

def remaining (f u v : T) := if f = 1 then (u-v).val else (v-u).val
def rank (w : ℤ) (f u v : T) := if w = 0 then remaining f u v else 3

theorem wound_drop (w : ℤ) (hw : w ≠ 0) (f u v s : T) :
    rank 0 f u (v+s) < rank w f u v := by
  rw [show rank w f u v = 3 by simp [rank, hw]]
  change remaining f u (v+s) < 3
  unfold remaining
  split <;> exact Fin.isLt _

theorem level_drop : ∀ f u v : T, f ≠ 0 → u ≠ v →
    rank 0 f u (v + step f 0 0 0 0) < rank 0 f u v := by decide

theorem common_reference : ∀ a b s : T, a = b+s ↔ s = a-b := by decide

-- Rooting the tree is a proof device only. The blocker function
-- takes adjacent vertices to different depths. The lower neighbour
-- of a child is unique, hence every up-then-down is a mutual veto.
theorem mutual_wait {V : Type} (f : V → V) (d : V → ℕ) (root : V) (N : ℕ)
    (hr : d root = 0) (hmax : ∀ v, d v ≤ N)
    (edge : ∀ v, d (f v) ≠ d v)
    (back : ∀ v, d v < d (f v) → d (f (f v)) < d (f v) → f (f v) = v) :
    ∃ v, f (f v) = v := by
  by_contra h
  have climb : ∀ n : ℕ, ∃ v, n ≤ d v ∧ d v < d (f v) := by
    intro n
    induction n with
    | zero =>
      have := edge root
      exact ⟨root, Nat.zero_le _, by omega⟩
    | succ n ih =>
      obtain ⟨v, h₁, h₂⟩ := ih
      have h₃ : ¬ d (f (f v)) < d (f v) := fun p => h ⟨v, back v h₂ p⟩
      have := edge (f v)
      exact ⟨f v, by omega, by omega⟩
  obtain ⟨v, hv, _⟩ := climb (N+1)
  have := hmax v
  omega

-- One step of the reserve recurrence and of a remount.
theorem credit (bank need earned cap : ℕ)
    (h : need - earned ≤ bank) (hc : need ≤ cap) :
    need ≤ min cap (bank + earned) := by omega

theorem replace (bank need : ℕ) (h : 2 + need ≤ bank) :
    2 ≤ bank ∧ need ≤ bank - 2 := by omega

theorem edge_cost : 32 - 14 - 6 = (12:ℕ) ∧ 2*12 = (24:ℕ) := by decide

end KitRepair
