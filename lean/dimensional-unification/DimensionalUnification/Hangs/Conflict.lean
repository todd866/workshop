import DimensionalUnification.Hangs.Hysteresis

/-!
# Folding conflict, curvature and hysteresis are one thing

The author (23 December 2026): "this problem of how does a universe fold up into a three-dimensional whole follows very similar principles to protein
folding."

This file proves one place where they are the same problem. Take any set of places. Each has a state in a group `G`. Between some places there is a
want: from `i` to `j`, the state should change by `c i j` (`Meets`). In a folding chain a place is a fold, `G` can be yes or no, and a want is a
contact. In spacetime a place is a point, `G` is the turns of a frame, and a want is how the frame should be carried from one point to the next.

* `meets_iff`: **all the wants can be met together exactly when what is carried from one place to another does not depend on the way taken.** For a
  chain this says that it has no conflict. For spacetime it says that it has no curvature.
* `chain_meets`: wants along a line are always met, so there is no conflict in one dimension. It takes a second way round.
* `unique`: when they are met, the state is settled up to one element of `G` for the whole. That one is free: which frame, or which way is yes.
* `some_want_fails`: if two ways to one place disagree, every state fails one of the wants along them. **So the conflict is not in any one want, and
  no choice of state removes it.** A state can only choose which want is given up.
* `conflict_le`: with `n` such disagreements that share no want, every state gives up at least `n`.

**The whole has no conflict.** Now keep, with each place, what was carried there. That is a state of a larger whole, and the place is a view of it.
* `whole_has_none`: **there, every want is met, whatever the wants are**, by construction. `step_back`: and each step can be undone.
* `slice_iff`: to meet all the wants below is to pick one state above each place so that every step keeps to the ones picked. **So conflict is not in
  the whole. It is that no such slice of the whole exists.**
* `conflict_iff_loop`: **there is a conflict exactly when some loop brings the view back to its place and does not bring the whole back.** That is
  hysteresis, made of steps that can each be undone. For a frame in spacetime it is curvature.

**Give up, or go up.**
* `go_up_iff`: the wants that have to be given up are those that need something new, one free element of `G` on each. For phases this is
  `Hysteresis.let_go_or_go_up`, where the new thing is a mode. Here it holds for frames as well.
* `new_le`: so `n` disagreements that share no want need at least `n` new elements.
* `phases_iff`: a want between two phases of the prime whole is one of the relations of `Hysteresis`. So how a pattern without conflict is reached is
  settled there: it is never more than half a turn away (`Hysteresis.half_a_turn`), and the evolution goes there (`Hysteresis.flow_turns`).

**One of each.**
* `three_folds`: three yes-or-no folds, of which each wants to differ from the other two. They cannot all have what they want.
* `eighth_of_sphere`: carry a frame round an eighth of a sphere. Each side turns it by a quarter. It comes back turned, so no choice of frames makes
  the sphere flat.

**How this is meant.** What a folding chain has to give up and what makes a space curved are the same obstruction, for two groups. Then a chain with
little conflict, which folds fast, corresponds to a space that is nearly flat. Einstein's equation ties part of the curvature to
energy. Read in this way, where there is energy the whole cannot meet every want of its three-dimensional part. Empty space can be curved as well, as
in a gravitational wave, so energy is not the only place. This is a reading, and nothing here depends on it.

**What is known already.** The pieces. Conflict of this kind is called frustration, and Toulouse (1977) described it in spin glasses as a gauge field
whose loops do not close. Proteins fold because they have little of it (Bryngelson and Wolynes 1987). Regge (1961) put curvature into general
relativity as the failure of flat pieces to close around an edge. Packings that conflict in flat space can fit in a curved one: regular tetrahedra
do not fill flat space, and close up on a 3-sphere (Sadoc and Mosseri 1999). What a loop
leaves behind is the holonomy of a connection, and the larger whole is its principal bundle.

**What is taken.** The wants. **Not shown.** What sets them, for a chain or for the whole. For frames, that the evolution of the whole reaches a
pattern: `Hysteresis` has that for phases. That curvature found in this way is that of a smooth metric. Anything about dimension three.
-/

namespace DimensionalUnification.Conflict

variable {V G : Type*} [Group G] {E : V → V → Prop} {c : V → V → G} {r : V}

/-- The state `g` meets every want: along each link of `E` it changes by `c`. -/
def Meets (E : V → V → Prop) (c : V → V → G) (g : V → G) : Prop := ∀ i j, E i j → g j = c i j * g i

/-- Some way from `r` to a place carries this much. -/
inductive Carries (E : V → V → Prop) (c : V → V → G) (r : V) : V → G → Prop
  | start : Carries E c r r 1
  | step {i j : V} {a : G} : Carries E c r i a → E i j → Carries E c r j (c i j * a)

theorem Carries.eq {g : V → G} (h : Meets E c g) {i : V} {a : G} (w : Carries E c r i a) : g i = a * g r := by
  induction w with
  | start => rw [one_mul]
  | step _ e ih => rw [h _ _ e, ih, mul_assoc]

/-- **THEOREM** (no conflict is no curvature). Let some way lead from `r` to every place. All the wants can be met together exactly when what is
carried to a place does not depend on the way. -/
theorem meets_iff (all : ∀ i, ∃ a, Carries E c r i a) :
    (∃ g, Meets E c g) ↔ ∀ i a b, Carries E c r i a → Carries E c r i b → a = b := by
  constructor
  · rintro ⟨g, h⟩ i a b ha hb
    exact mul_right_cancel ((ha.eq h).symm.trans (hb.eq h))
  · intro h
    choose g hg using all
    exact ⟨g, fun i j e => h j _ _ (hg j) (.step (hg i) e)⟩

/-- **THEOREM** (no conflict along a line). -/
theorem chain_meets (c : ℕ → ℕ → G) : ∃ g, Meets (fun i j => j = i + 1) c g :=
  ⟨fun n => Nat.rec 1 (fun i a => c i (i + 1) * a) n, by rintro i _ rfl; rfl⟩

/-- **THEOREM** (one free choice). Two states that meet the same wants differ by one element of the group, the same everywhere. -/
theorem unique (all : ∀ i, ∃ a, Carries E c r i a) {g g' : V → G} (h : Meets E c g) (h' : Meets E c g') : ∃ x, ∀ i, g' i = g i * x :=
  ⟨(g r)⁻¹ * g' r, fun i => by
    obtain ⟨a, ha⟩ := all i
    rw [ha.eq h, ha.eq h', mul_assoc, mul_inv_cancel_left]⟩

/-- **THEOREM** (the conflict cannot be removed). If two ways to one place disagree, every state fails a want along them. -/
theorem some_want_fails {i : V} {a b : G} (ha : Carries E c r i a) (hb : Carries E c r i b) (hab : a ≠ b) (g : V → G) :
    ∃ i j, E i j ∧ g j ≠ c i j * g i := by
  by_contra h
  push Not at h
  exact hab (mul_right_cancel ((ha.eq h).symm.trans (hb.eq h)))

/-- **THEOREM** (how much has to be given up). Take disagreements that share no want. Every state gives up at least one want for each. -/
theorem conflict_le {ι : Type*} [Fintype ι] {F : ι → V → V → Prop} (apart : ∀ m n i j, F m i j → F n i j → m = n)
    (bad : ∀ n, ∃ r i a b, Carries (F n) c r i a ∧ Carries (F n) c r i b ∧ a ≠ b) (g : V → G) (D : Finset (V × V))
    (given : ∀ n i j, F n i j → g j ≠ c i j * g i → (i, j) ∈ D) : Fintype.card ι ≤ D.card := by
  have h : ∀ n, ∃ e : V × V, F n e.1 e.2 ∧ e ∈ D := fun n => by
    obtain ⟨r, i, a, b, ha, hb, hab⟩ := bad n
    obtain ⟨i, j, e, he⟩ := some_want_fails ha hb hab g
    exact ⟨(i, j), e, given n i j e he⟩
  choose e he hD using h
  exact Finset.card_le_card_of_injOn e (fun n _ => hD n) fun m _ n _ hmn => apart m n _ _ (he m) (hmn ▸ he n)

/-! ### The whole above the places -/

/-- One step of the larger whole. Its states are a place with what has been carried there. -/
def Step (E : V → V → Prop) (c : V → V → G) (s t : V × G) : Prop := E s.1 t.1 ∧ t.2 = c s.1 t.1 * s.2

/-- **THEOREM** (the whole has no conflict). In the larger whole every want is met, whatever the wants are. -/
theorem whole_has_none (E : V → V → Prop) (c : V → V → G) : Meets (Step E c) (fun s t => c s.1 t.1) Prod.snd := fun _ _ h => h.2

/-- Each want can be read either way: the way back is the inverse. -/
def TwoWay (E : V → V → Prop) (c : V → V → G) : Prop := ∀ i j, E i j → E j i ∧ c j i = (c i j)⁻¹

/-- **THEOREM** (each step can be undone). -/
theorem step_back (two : TwoWay E c) {s t : V × G} (h : Step E c s t) : Step E c t s :=
  ⟨(two _ _ h.1).1, by rw [(two _ _ h.1).2, h.2, inv_mul_cancel_left]⟩

/-- **THEOREM** (conflict is a missing slice). A state of the places meets every want exactly when the steps of the whole keep to it. -/
theorem slice_iff {g : V → G} : Meets E c g ↔ ∀ s t, Step E c s t → s.2 = g s.1 → t.2 = g t.1 :=
  ⟨fun h s t w hs => by rw [w.2, hs, h _ _ w.1], fun h i j e => (h (i, g i) (j, c i j * g i) ⟨e, rfl⟩ rfl).symm⟩

theorem Carries.trans {i j : V} {a b : G} (h : Carries E c r i a) (k : Carries E c i j b) : Carries E c r j (b * a) := by
  induction k with
  | start => rwa [one_mul]
  | step _ e ih => rw [mul_assoc]; exact ih.step e

theorem Carries.back (two : TwoWay E c) {i : V} {a : G} (h : Carries E c r i a) : Carries E c i r a⁻¹ := by
  induction h with
  | start => rw [inv_one]; exact .start
  | step _ e ih =>
    rw [mul_inv_rev, ← (two _ _ e).2, ← mul_one (c _ _)]
    exact (Carries.start.step (two _ _ e).1).trans ih

/-- **THEOREM** (conflict is hysteresis). Let every want be read either way, and let some way lead from `r` to every place. The wants cannot all be
met exactly when some loop from `r` comes back to `r` with something other than it left with. -/
theorem conflict_iff_loop (two : TwoWay E c) (all : ∀ i, ∃ a, Carries E c r i a) : (¬ ∃ g, Meets E c g) ↔ ∃ a ≠ 1, Carries E c r r a := by
  rw [meets_iff all]
  constructor
  · intro h
    push Not at h
    obtain ⟨i, a, b, ha, hb, hab⟩ := h
    exact ⟨b⁻¹ * a, fun h => hab (inv_mul_eq_one.mp h).symm, ha.trans (hb.back two)⟩
  · rintro ⟨a, h1, ha⟩ h
    exact h1 (h r a 1 ha .start)

/-- **THEOREM** (give up, or go up). Put a free element of the group on each want in `S`. Then all the wants can be met exactly when those outside `S`
can be met without it. -/
theorem go_up_iff (S : V → V → Prop) : (∃ (g : V → G) (y : V → V → G), (∀ i j, ¬ S i j → y i j = 1) ∧ Meets E (fun i j => c i j * y i j) g) ↔
    ∃ g, Meets (fun i j => E i j ∧ ¬ S i j) c g := by
  classical
  constructor
  · rintro ⟨g, y, hy, h⟩
    exact ⟨g, fun i j e => by simpa [hy i j e.2] using h i j e.1⟩
  · rintro ⟨g, h⟩
    refine ⟨g, fun i j => if S i j then (c i j)⁻¹ * g j * (g i)⁻¹ else 1, fun i j hs => ite_eq_right hs, fun i j e => ?_⟩
    by_cases hs : S i j
    · simp [hs, mul_assoc]
    · simp [hs, h i j ⟨e, hs⟩]

/-- **THEOREM** (how much new it takes). Take disagreements that share no want. To meet all the wants takes something new on at least one for each. -/
theorem new_le {ι : Type*} [Fintype ι] {F : ι → V → V → Prop} (sub : ∀ n i j, F n i j → E i j) (apart : ∀ m n i j, F m i j → F n i j → m = n)
    (bad : ∀ n, ∃ r i a b, Carries (F n) c r i a ∧ Carries (F n) c r i b ∧ a ≠ b) {g : V → G} {y : V → V → G} (D : Finset (V × V))
    (new : ∀ i j, (i, j) ∉ D → y i j = 1) (h : Meets E (fun i j => c i j * y i j) g) : Fintype.card ι ≤ D.card :=
  conflict_le apart bad g D fun n i j f k => by
    by_contra hD
    exact k (by simpa [new i j hD] using h i j (sub n i j f))

open Finsupp Whole Hysteresis in
/-- **THEOREM** (wants between phases). For phases of the prime whole, a want is a relation of `Hysteresis` with the value it is to have. -/
theorem phases_iff {E : Nat.Primes → Nat.Primes → Prop} (c : Nat.Primes → Nat.Primes → ModePhase) (θ : State) :
    Meets E (fun p q => Multiplicative.ofAdd (c p q)) (fun p => Multiplicative.ofAdd (θ p)) ↔
      ∀ p q, E p q → relPhase θ (single q 1 - single p 1) = c p q := by
  refine forall₂_congr fun p q => imp_congr_right fun _ => ?_
  rw [← ofAdd_add, Multiplicative.ofAdd.injective.eq_iff, map_sub, sub_eq_iff_eq_add]
  simp [relPhase]

/-! ### One of each -/

/-- Three places in a ring. -/
def Ring (i j : Fin 3) : Prop := j = i + 1

/-- What is carried once round a ring of three. -/
theorem once_round (c : Fin 3 → Fin 3 → G) : Carries Ring c 0 0 (c 2 0 * (c 1 2 * (c 0 1 * 1))) :=
  .step (.step (.step .start (show Ring 0 1 from rfl)) (show Ring 1 2 from rfl)) (show Ring 2 0 from rfl)

/-- **THEOREM** (three folds in conflict). Three yes-or-no folds, each of which wants to differ from the next, never all have what they want. -/
theorem three_folds (g : Fin 3 → Multiplicative (ZMod 2)) : ∃ i j, Ring i j ∧ g j ≠ Multiplicative.ofAdd 1 * g i :=
  some_want_fails (c := fun _ _ => Multiplicative.ofAdd (1 : ZMod 2)) (once_round _) .start (by decide) g

/-- A turn by a quarter that takes each axis to the next: about `z`, then `x`, then `y`. -/
def quarter : Fin 3 → (Matrix (Fin 3) (Fin 3) ℤ)ˣ
  | 0 => ⟨!![0, -1, 0; 1, 0, 0; 0, 0, 1], !![0, 1, 0; -1, 0, 0; 0, 0, 1], by decide, by decide⟩
  | 1 => ⟨!![1, 0, 0; 0, 0, -1; 0, 1, 0], !![1, 0, 0; 0, 0, 1; 0, -1, 0], by decide, by decide⟩
  | 2 => ⟨!![0, 0, 1; 0, 1, 0; -1, 0, 0], !![0, 0, -1; 0, 1, 0; 1, 0, 0], by decide, by decide⟩

/-- **THEOREM** (an eighth of a sphere is curved). Its corners are the three axes, and a frame is carried from each to the next by a quarter turn. No
choice of frames at the corners agrees with all three. -/
theorem eighth_of_sphere (g : Fin 3 → (Matrix (Fin 3) (Fin 3) ℤ)ˣ) : ∃ i j, Ring i j ∧ g j ≠ quarter i * g i :=
  some_want_fails (c := fun i _ => quarter i) (once_round _) .start (by decide) g

end DimensionalUnification.Conflict

#print axioms DimensionalUnification.Conflict.meets_iff
#print axioms DimensionalUnification.Conflict.chain_meets
#print axioms DimensionalUnification.Conflict.unique
#print axioms DimensionalUnification.Conflict.some_want_fails
#print axioms DimensionalUnification.Conflict.conflict_le
#print axioms DimensionalUnification.Conflict.whole_has_none
#print axioms DimensionalUnification.Conflict.step_back
#print axioms DimensionalUnification.Conflict.slice_iff
#print axioms DimensionalUnification.Conflict.conflict_iff_loop
#print axioms DimensionalUnification.Conflict.go_up_iff
#print axioms DimensionalUnification.Conflict.new_le
#print axioms DimensionalUnification.Conflict.phases_iff
#print axioms DimensionalUnification.Conflict.three_folds
#print axioms DimensionalUnification.Conflict.eighth_of_sphere
