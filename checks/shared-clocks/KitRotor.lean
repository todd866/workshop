import Mathlib

namespace KitRotor
open scoped Function

def wall (x : ℕ) : Bool := decide (x = 0)
def turn (p x : ℕ) := (x+1)%p
def back (p y : ℕ) := if y=0 then p-1 else y-1

theorem tick (p x : ℕ) (h : x < p) :
    turn p x = if x+1 = p then 0 else x+1 := by
  unfold turn
  split
  · rename_i he
    rw [he, Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by omega)

theorem untick (p x : ℕ) (h : x < p) : back p (turn p x) = x := by
  rw [tick p x h]
  unfold back
  split
  · simp
    omega
  · simp

def carry (c w v : Bool) := (c ^^ w) ^^ v

theorem erase_work (c w v : Bool) : carry (carry c w v) w v = c := by
  cases c <;> cases w <;> cases v <;> decide

theorem repair (s t c v : Bool) :
    ((s ^^ c) ^^ (t ^^ carry c (s ^^ t) v)) = v := by
  cases s <;> cases t <;> cases c <;> cases v <;> decide

theorem reverse_gate (s c w v : Bool) :
    ((s ^^ c) ^^ carry (carry c w v) w v) = s := by
  rw [erase_work]
  cases s <;> cases c <;> decide

theorem all_offsets {ι : Type} (p a : ι → ℕ) (t : Finset ι)
    (hp : ∀ i ∈ t, p i ≠ 0) (hc : Set.Pairwise (↑t : Set ι) (Nat.Coprime on p)) :
    ∃ k < ∏ i ∈ t, p i, ∀ i ∈ t, k ≡ a i [MOD p i] := by
  exact ⟨(Nat.chineseRemainderOfFinset a p t hp hc).val,
    Nat.chineseRemainderOfFinset_lt_prod a p hp hc,
    (Nat.chineseRemainderOfFinset a p t hp hc).property⟩

theorem persists (p x : ℕ) (h : x < p) :
    turn p x ≠ 0 ↔ x+1 < p := by
  rw [tick p x h]
  split <;> omega

end KitRotor

namespace KitRotor

theorem window {ι : Type} (bad : ι → Finset ℕ) (links : Finset ι)
    (h : ∀ i ∈ links, (bad i).card ≤ 1) :
    (links.biUnion bad).card ≤ links.card := by
  calc
    _ ≤ ∑ i ∈ links, (bad i).card := Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ links, 1 := Finset.sum_le_sum h
    _ = _ := by simp

end KitRotor
