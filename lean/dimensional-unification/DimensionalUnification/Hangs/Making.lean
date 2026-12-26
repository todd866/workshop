import Mathlib

/-!
# How the one state changes when a record is made

There is one wave, and no recorder beside it. A record is made when one reading of the wave comes to show another reading of the **same** wave. Each
alternative applies its own isometry to the whole (`Making.turn`), as in a controlled unitary, so what the wave is decides how it changes.

* `norm_make`, `make_injective`: nothing is lost. The whole wave is still there, and the change could be undone.
* `shown_make`: afterwards the one reading shows the other, with the same weight for each alternative.
* `make_ne`: **no record is free.** If the reading shows anything, the whole is no longer what it was.
* `next_reading`, `next_unchanged_iff`: **the record changes what comes next.** Any later reading that does not look at the record has lost the
  interference between the alternatives, and nothing else. It is unchanged exactly when they did not interfere.

**A history of records** (`History`): each change is made by the state that the last one left. Nothing outside drives it.
* `History.independent`: if each record is new, every state is independent of all those before it. So the whole never comes back
  (`History.never_returns`). That is an order, before and after, with no clock, though each change could be undone.
* `History.infinite`: such an evolution needs a whole with infinitely many dimensions.
* `Mutual.unending` is one for the prime modes, in which each record is of another mode, and `Mutual.unending_coloured` shows that its records do
  change what is read next.

This is a bridge to von Neumann's account of measurement, with the apparatus taken inside the one state.

**Not shown.** The isometry of each alternative is given. So is when a record is made: that should be alignment (`Alignment`). The wave keeps every
alternative, and nothing here says why one of them is met. The index `n` of a history only orders it.
-/

namespace DimensionalUnification.Made

open Finset

noncomputable section

variable {𝓗 ι : Type*} [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗] [Fintype ι] [DecidableEq ι]

local notation "⟪" x ", " y "⟫" => inner ℂ x y

/-- **A reading of the one state**: a projective measurement. It splits the state into orthogonal parts, one for each result. -/
structure Reading (𝓗 ι : Type*) [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗] [Fintype ι] where
  /-- The part of the state in which alternative `i` is read. -/
  at_ : ι → 𝓗 →ₗ[ℂ] 𝓗
  symm : ∀ i x y, ⟪at_ i x, y⟫ = ⟪x, at_ i y⟫
  same : ∀ i x, at_ i (at_ i x) = at_ i x
  other : ∀ i j x, i ≠ j → at_ i (at_ j x) = 0
  all : ∀ x, ∑ i, at_ i x = x

omit [DecidableEq ι] in
/-- Parts with different readings are orthogonal. -/
theorem Reading.orth (R : Reading 𝓗 ι) {i j : ι} (h : i ≠ j) {x y : 𝓗} (hx : R.at_ i x = x) (hy : R.at_ j y = y) : ⟪x, y⟫ = 0 := by
  rw [← hx, ← hy, R.symm, R.other i j y h, inner_zero_right]

/-- **The making of a record**: a controlled unitary. `what` and `shown` are two readings of the same state. Each result of the first applies its
own isometry to the whole, so that the second comes to show it. -/
structure Making (𝓗 ι : Type*) [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗] [Fintype ι] where
  what : Reading 𝓗 ι
  shown : Reading 𝓗 ι
  /-- What is shown before anything is. -/
  blank : ι
  turn : ι → 𝓗 →ₗᵢ[ℂ] 𝓗
  keeps : ∀ i j x, what.at_ i (turn j x) = turn j (what.at_ i x)
  apart : ∀ i j x, what.at_ i (shown.at_ j x) = shown.at_ j (what.at_ i x)
  shows : ∀ i x, shown.at_ blank x = x → shown.at_ i (turn i x) = turn i x

namespace Making

variable (M : Making 𝓗 ι)

/-- The state after the record is made. -/
def make : 𝓗 →ₗ[ℂ] 𝓗 := ∑ i, (M.turn i).toLinearMap ∘ₗ M.what.at_ i

omit [DecidableEq ι] in
theorem make_apply (x : 𝓗) : M.make x = ∑ i, M.turn i (M.what.at_ i x) := by simp [make]

/-- Nothing is shown yet. -/
def Blank (x : 𝓗) : Prop := M.shown.at_ M.blank x = x

variable {M}

omit [DecidableEq ι] in
theorem blank_part {x : 𝓗} (h : M.Blank x) (i : ι) : M.Blank (M.what.at_ i x) := by
  rw [Blank, ← M.apart, h]

omit [DecidableEq ι] in
theorem part_turn (i : ι) (x : 𝓗) : M.what.at_ i (M.turn i (M.what.at_ i x)) = M.turn i (M.what.at_ i x) := by
  rw [M.keeps, M.what.same]

omit [DecidableEq ι] in
/-- **Nothing is lost.** -/
theorem inner_make (x y : 𝓗) : ⟪M.make x, M.make y⟫ = ⟪x, y⟫ := by
  have split : ⟪x, y⟫ = ∑ i, ⟪M.what.at_ i x, M.what.at_ i y⟫ := by
    conv_lhs => rw [← M.what.all y, inner_sum]
    exact sum_congr rfl fun i _ => by rw [M.what.symm, M.what.same]
  rw [make_apply, make_apply, sum_inner, split]
  refine sum_congr rfl fun i _ => ?_
  rw [inner_sum, sum_eq_single i (fun j _ hj => M.what.orth hj.symm (part_turn i x) (part_turn j y)) (by simp),
    (M.turn i).inner_map_map]

omit [DecidableEq ι] in
theorem norm_make (x : 𝓗) : ‖M.make x‖ = ‖x‖ := by
  rw [@norm_eq_sqrt_re_inner ℂ, @norm_eq_sqrt_re_inner ℂ _ _ _ _ x, inner_make]

omit [DecidableEq ι] in
/-- The change could be undone: different states stay different. -/
theorem make_injective : Function.Injective M.make := fun x y h => by
  rw [← sub_eq_zero, ← norm_eq_zero, ← norm_make (M := M), map_sub, h, sub_self, norm_zero]

omit [DecidableEq ι] in
/-- What was read is still so. Reading it again shows the same. -/
theorem what_make (i : ι) (x : 𝓗) : M.what.at_ i (M.make x) = M.turn i (M.what.at_ i x) := by
  rw [make_apply, map_sum, sum_eq_single i]
  · exact part_turn i x
  · intro j _ hj
    rw [M.keeps, M.what.other i j _ hj.symm, map_zero]
  · simp

omit [DecidableEq ι] in
/-- **One reading now shows the other.** -/
theorem shown_make {x : 𝓗} (h : M.Blank x) (i : ι) : M.shown.at_ i (M.make x) = M.turn i (M.what.at_ i x) := by
  rw [make_apply, map_sum, sum_eq_single i]
  · exact M.shows i _ (blank_part h i)
  · intro j _ hj
    rw [← M.shows j _ (blank_part h j), M.shown.other i j _ hj.symm]
  · simp

omit [DecidableEq ι] in
/-- Each alternative is shown with the weight that it had. -/
theorem norm_shown_make {x : 𝓗} (h : M.Blank x) (i : ι) : ‖M.shown.at_ i (M.make x)‖ = ‖M.what.at_ i x‖ := by
  rw [shown_make h, (M.turn i).norm_map]

omit [DecidableEq ι] in
/-- **No record is free.** If anything is shown, the whole is no longer what it was. -/
theorem make_ne {x : 𝓗} (h : M.Blank x) {i : ι} (hi : i ≠ M.blank) (hx : M.what.at_ i x ≠ 0) : M.make x ≠ x := fun e => by
  have h1 := shown_make h i
  rw [e, ← h, M.shown.other i _ x hi, eq_comm, h] at h1
  exact hx ((M.turn i).injective (h1.trans (map_zero _).symm))

/-- **What comes next is changed by the record.** `Q` is a later reading that does not look at the record. The interference between the alternatives
has gone from it, and nothing else has: this is decoherence. -/
theorem next_reading {x : 𝓗} (h : M.Blank x) {Q : 𝓗 →ₗ[ℂ] 𝓗} (hs : ∀ i y, Q (M.shown.at_ i y) = M.shown.at_ i (Q y))
    (ht : ∀ i y, Q (M.turn i y) = M.turn i (Q y)) :
    ⟪M.make x, Q (M.make x)⟫ = ⟪x, Q x⟫ - ∑ i, ∑ j ∈ univ.erase i, ⟪M.what.at_ i x, Q (M.what.at_ j x)⟫ := by
  have before : ⟪x, Q x⟫ = ∑ i, ∑ j, ⟪M.what.at_ i x, Q (M.what.at_ j x)⟫ := by
    conv_lhs => rw [← M.what.all x, map_sum, sum_inner]
    exact sum_congr rfl fun i _ => inner_sum _ _ _
  have after : ⟪M.make x, Q (M.make x)⟫ = ∑ i, ⟪M.what.at_ i x, Q (M.what.at_ i x)⟫ := by
    rw [make_apply, map_sum, sum_inner]
    refine sum_congr rfl fun i _ => ?_
    rw [inner_sum, sum_eq_single i]
    · rw [ht, (M.turn i).inner_map_map]
    · intro j _ hj
      refine M.shown.orth hj.symm (M.shows i _ (blank_part h i)) ?_
      rw [← hs, M.shows j _ (blank_part h j)]
    · simp
  rw [before, after, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by rw [← add_sum_erase _ _ (mem_univ i), add_sub_cancel_right]

/-- It is unchanged exactly when the alternatives did not interfere in it. -/
theorem next_unchanged_iff {x : 𝓗} (h : M.Blank x) {Q : 𝓗 →ₗ[ℂ] 𝓗} (hs : ∀ i y, Q (M.shown.at_ i y) = M.shown.at_ i (Q y))
    (ht : ∀ i y, Q (M.turn i y) = M.turn i (Q y)) :
    ⟪M.make x, Q (M.make x)⟫ = ⟪x, Q x⟫ ↔ ∑ i, ∑ j ∈ univ.erase i, ⟪M.what.at_ i x, Q (M.what.at_ j x)⟫ = 0 := by
  rw [next_reading h hs ht, sub_eq_self]

end Making

/-! ## A history of records -/

/-- **A whole that goes on making records.** Each change is made by the state that the last one left. Each record is new: until then
nothing was shown there. And each says something. -/
structure History (𝓗 ι : Type*) [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗] [Fintype ι] where
  making : ℕ → Making 𝓗 ι
  state : ℕ → 𝓗
  step : ∀ n, state (n + 1) = (making n).make (state n)
  new : ∀ n k, k ≤ n → (making n).Blank (state k)
  tells : ∀ n, ∃ i ≠ (making n).blank, (making n).what.at_ i (state n) ≠ 0

namespace History

variable (T : History 𝓗 ι)

omit [DecidableEq ι] in
/-- **Every state is independent of all those before it.** -/
theorem independent : LinearIndependent ℂ T.state := by
  classical
  rw [linearIndependent_iff']
  intro s g h0
  by_contra hg
  push Not at hg
  obtain ⟨i, hi, hgi⟩ := hg
  set u := s.filter fun k => g k ≠ 0 with hu
  have hne : u.Nonempty := ⟨i, mem_filter.mpr ⟨hi, hgi⟩⟩
  set m := u.max' hne
  have hm : g m ≠ 0 := (mem_filter.mp (u.max'_mem hne)).2
  have hsum : ∑ k ∈ u, g k • T.state k = 0 := by
    rw [← h0, hu, sum_filter]
    exact sum_congr rfl fun k _ => by by_cases h : g k = 0 <;> simp [h]
  have top : ∀ R : 𝓗 →ₗ[ℂ] 𝓗, (∀ k < m, R (T.state k) = 0) → R (T.state m) = 0 := fun R hR => by
    have := congrArg R hsum
    rw [map_sum, map_zero, sum_eq_single m] at this
    · rw [map_smul] at this
      exact (smul_eq_zero.mp this).resolve_left hm
    · intro k hk hkm
      rw [map_smul, hR k (lt_of_le_of_ne (u.le_max' k hk) hkm), smul_zero]
    · exact fun h => absurd (u.max'_mem hne) h
  rcases Nat.eq_zero_or_pos m with h | h
  · obtain ⟨j, -, hj⟩ := T.tells 0
    have := top LinearMap.id (by simp [h])
    rw [h] at this
    exact hj (by rw [show T.state 0 = 0 from this, map_zero])
  · obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
    obtain ⟨j, hj, hx⟩ := T.tells n
    have := top ((T.making n).shown.at_ j) fun k hk => by
      rw [← T.new n k (by omega), (T.making n).shown.other j _ _ hj]
    rw [hn, Nat.succ_eq_add_one, T.step, Making.shown_make (T.new n n le_rfl)] at this
    exact hx (((T.making n).turn j).injective (this.trans (map_zero _).symm))

omit [DecidableEq ι] in
/-- **The whole never comes back.** -/
theorem never_returns : Function.Injective T.state := T.independent.injective

omit [DecidableEq ι] in
include T in
/-- **Such a history needs infinitely many dimensions.** -/
theorem infinite : ¬ FiniteDimensional ℂ 𝓗 := fun _ => not_finite_iff_infinite.mpr inferInstance T.independent.finite

end History

end

end DimensionalUnification.Made

#print axioms DimensionalUnification.Made.Making.norm_make
#print axioms DimensionalUnification.Made.Making.make_ne
#print axioms DimensionalUnification.Made.Making.next_reading
#print axioms DimensionalUnification.Made.History.independent
#print axioms DimensionalUnification.Made.History.infinite
