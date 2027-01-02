import DimensionalUnification.Hangs.FixedPrice

/-!
# How the contest for modes settles

The whole is in one state. A division says which pocket each of its modes is in. A pocket defends the relations inside it, and nobody defends the ones
between pockets. This file follows the modes as they go one at a time to whichever pocket bids more. There is an order of moves and no clock.

## Theorems

* `lost_nonneg`, `one_pocket_loses_nothing`: a division leaves something undefended or nothing, and one pocket leaves nothing.
* `move`: **when a mode moves, what is left undefended falls by exactly the difference between the two bids.** So going to the pocket that bids most and
  losing the least of the whole are the same thing. Nothing has to choose.
* `settles`: it always comes to an end, in whatever order the modes move. It never goes round.
* `tips`: it runs away. A pocket that has taken one mode bids no less for each of the rest, and its rival bids no more to keep them.
* `swallowed`: with a fixed price of defence, a pocket at or below the threshold loses its modes one by one to any pocket at or above it.
* `stand_off`: two pockets past the threshold hold each other off. No single mode gains by moving, although joining the two whole would save an entire
  defence. So it can settle short of the best.

## Assumed

* A mode moves only when that leaves less undefended. What is undefended and lost has to be put back, and `Upkeep.work_eq` prices that.
* The whole's state is the same throughout, or is put back. If relations that nobody defends are gone before the next move, the later bids are lower.
* In `swallowed` and `stand_off` each pocket joins its modes in the best way for its size (`FixedPrice.price_exact`), and does so again after a move.

## Readings

* This gives a shape: small pockets go, and the large ones that are left are stable against each other. They can be parts of one whole without being
  joined into one.
* A first pocket past the threshold isn't made by this. Below it no mode gains by moving.

## Not shown

That the prime whole's own change makes these moves, or how large groups of modes come to move together.

## Sources

A game in which every player's gain is the change in one shared quantity is a potential game (Monderer and Shapley 1996).
-/

namespace DimensionalUnification.Settling

open DimensionalUnification.S0 DimensionalUnification.S1 DimensionalUnification.S3 DimensionalUnification.Upkeep DimensionalUnification.ModeGame
open DimensionalUnification.FixedPrice
open scoped BigOperators

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {σ : ι → Type*} [∀ i, Fintype (σ i)] [∀ i, DecidableEq (σ i)]
variable {β : Type*} [Fintype β] [DecidableEq β]
variable (g : ∀ i, ProbDist (σ i))

/-- The modes in pocket `b`, when `c` says which pocket each mode is in. -/
def pocket (c : ι → β) (b : β) : Finset ι := Finset.univ.filter fun i => c i = b

/-- What the pockets hold, each by itself. -/
def kept (p : ProbDist (∀ i, σ i)) (c : ι → β) : ℝ := ∑ b, holds g p (pocket c b)

/-- What the division leaves undefended: the relations between pockets. -/
def lost (p : ProbDist (∀ i, σ i)) (c : ι → β) : ℝ := holds g p Finset.univ - kept g p c

/-- No division holds more than the whole does. -/
theorem lost_nonneg (hg : ∀ i x, 0 < (g i).prob x) (p : ProbDist (∀ i, σ i)) (c : ι → β) : 0 ≤ lost g p c := by
  have h : ∀ B : Finset β, ∑ b ∈ B, holds g p (pocket c b) ≤ holds g p (B.biUnion (pocket c)) := by
    intro B
    induction B using Finset.induction_on with
    | empty => simp [holds_empty]
    | insert b B hb ih =>
      rw [Finset.sum_insert hb, Finset.biUnion_insert]
      have hd : Disjoint (pocket c b) (B.biUnion (pocket c)) := by
        rw [Finset.disjoint_left]
        intro i hi hi'
        obtain ⟨b', hb', hi'⟩ := Finset.mem_biUnion.1 hi'
        have e1 := (Finset.mem_filter.1 hi).2
        have e2 := (Finset.mem_filter.1 hi').2
        exact hb (by rwa [← e1, e2])
      have := between_nonneg g hg p hd
      unfold between at this
      linarith
  have h1 := h Finset.univ
  have h2 : Finset.univ.biUnion (pocket c) = Finset.univ := by ext i; simp [pocket]
  rw [h2] at h1
  exact sub_nonneg.2 h1

/-- One pocket leaves nothing out. -/
theorem one_pocket_loses_nothing (p : ProbDist (∀ i, σ i)) (b : β) : lost g p (fun _ : ι => b) = 0 := by
  rw [lost, kept, Finset.sum_eq_single b]
  · simp [pocket]
  · intro b' _ hb
    have : pocket (fun _ : ι => b) b' = ∅ := by ext i; simp [pocket, hb.symm]
    rw [this, holds_empty]
  · simp

/-- **A move saves exactly the difference between the bids.** -/
theorem move (p : ProbDist (∀ i, σ i)) (c : ι → β) (i : ι) {b : β} (hb : b ≠ c i) :
    lost g p c - lost g p (Function.update c i b) = bid g p (pocket c b) i - bid g p ((pocket c (c i)).erase i) i := by
  have h1 : pocket (Function.update c i b) b = insert i (pocket c b) := by
    ext j
    by_cases h : j = i <;> simp [pocket, h]
  have h2 : pocket (Function.update c i b) (c i) = (pocket c (c i)).erase i := by
    ext j
    by_cases h : j = i <;> simp [pocket, h, hb]
  have h3 : ∀ b' ∈ (Finset.univ.erase b).erase (c i), holds g p (pocket (Function.update c i b) b') = holds g p (pocket c b') := by
    intro b' hb'
    congr 1
    ext j
    by_cases h : j = i
    · have e1 : b ≠ b' := fun e => (Finset.mem_erase.1 (Finset.mem_erase.1 hb').2).1 e.symm
      have e2 : c i ≠ b' := fun e => (Finset.mem_erase.1 hb').1 e.symm
      simp [pocket, h, e1, e2]
    · simp [pocket, h]
  have hi : i ∈ pocket c (c i) := by simp [pocket]
  have hm : c i ∈ Finset.univ.erase b := Finset.mem_erase.2 ⟨hb.symm, Finset.mem_univ _⟩
  unfold lost kept bid
  rw [Finset.insert_erase hi, ← Finset.add_sum_erase _ _ (Finset.mem_univ b), ← Finset.add_sum_erase _ _ hm,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ b), ← Finset.add_sum_erase _ _ hm, Finset.sum_congr rfl h3, h1, h2]
  ring

/-- One step: a mode goes to a pocket that bids more for it than its own does. -/
def Step (p : ProbDist (∀ i, σ i)) (c' c : ι → β) : Prop :=
  ∃ i b, b ≠ c i ∧ bid g p ((pocket c (c i)).erase i) i < bid g p (pocket c b) i ∧ c' = Function.update c i b

/-- Every step leaves less undefended. -/
theorem step_saves {p : ProbDist (∀ i, σ i)} {c' c : ι → β} (h : Step g p c' c) : lost g p c' < lost g p c := by
  obtain ⟨i, b, hb, h1, rfl⟩ := h
  have := move g p c i hb
  linarith

/-- **It always settles**, in whatever order the modes move. -/
theorem settles (p : ProbDist (∀ i, σ i)) : WellFounded (Step g p (β := β)) :=
  Subrelation.wf (fun h => step_saves g h) (@Finite.wellFounded_of_trans_of_irrefl (ι → β) _ (fun c' c => lost g p c' < lost g p c)
    ⟨fun _ _ _ => lt_trans⟩ ⟨fun _ => lt_irrefl _⟩)

/-- **It tips.** When a pocket takes one mode from another, its bid for each of the rest can only rise, and what the other has to keep them with can
only fall. -/
theorem tips (hg : ∀ i x, 0 < (g i).prob x) (p : ProbDist (∀ i, σ i)) {A C : Finset ι} {i j : ι} (hij : i ≠ j) (hjC : j ∉ C) :
    bid g p C j ≤ bid g p (insert i C) j ∧ bid g p ((A.erase i).erase j) j ≤ bid g p (A.erase j) j :=
  ⟨grown_bids_more g hg p (Finset.subset_insert _ _) (by simp [hij.symm, hjC]),
    grown_bids_more g hg p (Finset.erase_subset_erase _ (Finset.erase_subset _ _)) (by simp)⟩

/-! ## Where it settles, when defence has a price -/

/-- **A small pocket is swallowed.** If one is at or below the threshold and another at or above it, every move to the larger gains. -/
theorem swallowed {m s t : ℕ} (hs : s ≤ m) (ht : m ≤ t) : keeps m s + keeps m t < keeps m (s - 1) + keeps m (t + 1) := by
  unfold keeps; omega

/-- **Two large pockets hold each other off.** Past the threshold no mode gains by moving, though joining them whole would save a defence. -/
theorem stand_off {m s t : ℕ} (hs : m < s) (ht : m ≤ t) : keeps m (s - 1) + keeps m (t + 1) = keeps m s + keeps m t ∧
    keeps m (s + t) = keeps m s + keeps m t + m := by
  unfold keeps; omega

end

end DimensionalUnification.Settling

#print axioms DimensionalUnification.Settling.lost_nonneg
#print axioms DimensionalUnification.Settling.one_pocket_loses_nothing
#print axioms DimensionalUnification.Settling.move
#print axioms DimensionalUnification.Settling.settles
#print axioms DimensionalUnification.Settling.tips
#print axioms DimensionalUnification.Settling.swallowed
#print axioms DimensionalUnification.Settling.stand_off
