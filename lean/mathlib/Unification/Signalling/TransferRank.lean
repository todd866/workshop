import Unification.Signalling.TransferLocal

/-! What can one user infer from its own busy clock? -/
namespace Unification.Signalling.TransferRank
open TransferQueue

-- The same total delay can mean either zero or 57 matching predecessors.
theorem totals (r : Nat) (others : List Nat)
    (n : others.length = 114) (miss : r ∉ others) :
    delay r others = delay r (List.replicate 57 r) := by
  rw [(free _ _).2 miss, n, cost]
  simp

-- On each request of the focal role, exactly 58 roles request service.
-- If all other roles precede it once, the trace equals 57 identical users.
theorem indistinguishable (active : Nat → Nat)
    (h : ∀ j, j < 58 → active j = 58)
    (decideClash : (Nat → Nat) → Bool) :
    decideClash (fun j => if j < 58 then active j - 1 else 0) =
    decideClash (fun j => if j < 58 then 57 else 0) := by
  congr 1
  funext j
  split
  · rw [h j (by assumption)]
  · rfl

-- A joint service round. Slot length q with jitter d, clock error e.
def possible (q d e i t : Nat) : Prop :=
  i*(q-d) ≤ t+e ∧ t ≤ i*(q+d)+e

theorem unique (q d e i j t : Nat) (sep : 227*d + 2*e < q)
    (ij : i < j) (hj : j ≤ 114)
    (a : possible q d e i t) (b : possible q d e j t) : False := by
  have h := Nat.mul_le_mul_right q (show i+1 ≤ j by omega)
  have u := Nat.mul_le_mul_right d (show i ≤ 113 by omega)
  have v := Nat.mul_le_mul_right d hj
  unfold possible at a b
  obtain ⟨bl, _⟩ := b
  obtain ⟨_, au⟩ := a
  rw [Nat.mul_sub] at bl
  rw [Nat.mul_add] at au
  rw [Nat.add_mul] at h
  omega

theorem ambiguity (q d e : Nat) (bad : q ≤ 227*d + 2*e) :
    ∃ t, possible q d e 113 t ∧ possible q d e 114 t := by
  refine ⟨113*(q+d)+e, ?_⟩
  unfold possible
  omega

-- In the disjoint regime a receiver can count the earlier intervals passed.
def decode (q d e t : Nat) : Nat := (t+e) / (q-d)

theorem recover (q d e i t : Nat) (sep : 227*d + 2*e < q)
    (hi : i ≤ 114) (a : possible q d e i t) :
    min 114 (decode q d e t) = i := by
  have pos : 0 < q-d := by omega
  have lo : i ≤ decode q d e t := (Nat.le_div_iff_mul_le pos).mpr a.1
  by_cases h : i = 114
  · omega
  have cap : decode q d e t < i+1 := by
    apply (Nat.div_lt_iff_lt_mul pos).mpr
    apply Nat.lt_of_not_ge
    intro le
    apply unique q d e i (i+1) t sep (by omega) (by omega) a
    exact ⟨le, by rw [Nat.add_mul]; have := a.2; omega⟩
  omega

end Unification.Signalling.TransferRank
