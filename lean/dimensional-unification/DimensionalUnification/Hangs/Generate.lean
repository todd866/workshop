import DimensionalUnification.Hangs.Program

/-!
# How a reversible substrate makes its own layer

Take two parts of one substrate. The first is a set of nested loops (`Program`), and the second is anything at all, `Y`. The second moves by what
the first loop shows (`turn`). Then the first moves by how the second stands (`carry`). That is the whole `law`. Each half changes one part and
leaves the other as it was, so each can be undone, and so can the law.

**The history is kept in the substrate.** Nothing outside it is needed.
* `kept_inside`: when the loops wind at each step, what the first loop showed `k` steps ago is what the loop at the depth `N ^ k` shows now.

**It can be programmed.**
* `programmable`: **one law carries out any list of moves.** Which list it is lies in the state of the loops, and not in the law.

**What is seen has autonomous dynamics.** The view is the first loop and `Y`.
* `view_autonomous_law`: the view at each step settles the view at the next. So whoever has only the view finds an equation there, and needs no
  whole.
* `view_irreversible`: **that law cannot be undone**, though the law of the whole can. Different views go to the same one.

**Hysteresis.** Let `Y` say whether the loops wind or unwind.
* `hysteresis`: **two states show the same now, and showed different things before. They go on to show different things again.** So what is seen
  next is settled by what was gone through, and not by what is seen. In this smallest case the law only winds and unwinds in turn.

So a layer needs no more than two parts that move by each other in turn. It has autonomous dynamics while the loops wind, and a past that comes back
when they unwind.

**What is taken.** The nested loops, and that the parts take turns. A choice made by one part with no turn-taking is not looked at. The loops are
locked to each other: the deeper ones settle all the rest, so together they are one thread, and not the endless free modes of the whole. `Y` is put
in from outside. `LineProgram` does this with a line of the whole's own modes.

**What is not shown.** That the prime modes of the whole hold such loops. That space and time are a view of this kind, or that the law of the view
can be Einstein's equation. That this layer is the one that wastes least: `Translate` says what any layer has to keep, and `HorizonCoupling` what a
horizon has to take.
-/

namespace DimensionalUnification.Generate

open Function DimensionalUnification.Program DimensionalUnification.WholeRecord DimensionalUnification.Whole

noncomputable section

variable {N : ℕ+} {Y : Type*}

/-- The second part moves by what the first loop shows. -/
def turn (A : ZMod N → Y ≃ Y) : Nested × Y ≃ Nested × Y where
  toFun s := (s.1, A (step N (s.1.1 1)) s.2)
  invFun s := (s.1, (A (step N (s.1.1 1))).symm s.2)
  left_inv s := by simp
  right_inv s := by simp

/-- The loops move by how the second part stands. -/
def carry (G : Y → Nested ≃ Nested) : Nested × Y ≃ Nested × Y where
  toFun s := (G s.2 s.1, s.2)
  invFun s := ((G s.2).symm s.1, s.2)
  left_inv s := by simp
  right_inv s := by simp

/-- **The law**: each part moves by the other, in turn. It can be undone, whatever the moves are. -/
def law (A : ZMod N → Y ≃ Y) (G : Y → Nested ≃ Nested) : Nested × Y ≃ Nested × Y := (turn A).trans (carry G)

theorem law_apply (A : ZMod N → Y ≃ Y) (G : Y → Nested ≃ Nested) (s : Nested × Y) :
    law A G s = (G (A (step N (s.1.1 1)) s.2) s.1, A (step N (s.1.1 1)) s.2) := rfl

/-- The law in which the loops wind at every step. -/
abbrev winding (A : ZMod N → Y ≃ Y) : Nested × Y ≃ Nested × Y := law A fun _ => wind N

variable (A : ZMod N → Y ≃ Y)

theorem winding_loops (k : ℕ) (s : Nested × Y) : ((winding A)^[k] s).1 = (wind N)^[k] s.1 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply', iterate_succ_apply', law_apply, ih]

/-- **The history is kept in the substrate.** -/
theorem kept_inside (k : ℕ) (s : Nested × Y) : ((winding A)^[k] s).1.1 (N ^ k) = s.1.1 1 := by
  rw [winding_loops, remembers]

/-- **One law, any list of moves.** For each list `w` there is a state of the loops with which the law makes those moves, wherever `Y` starts. -/
theorem programmable (K : ℕ) (w : ℕ → ZMod N) :
    ∃ x : Nested, ∀ y : Y, ∀ k < K, ((winding A)^[k + 1] (x, y)).2 = A (w k) ((winding A)^[k] (x, y)).2 := by
  obtain ⟨x, hx⟩ := any_readings K w
  refine ⟨x, fun y k hk => ?_⟩
  rw [iterate_succ_apply', law_apply, winding_loops, hx k hk]

/-! ## What is seen -/

/-- What is seen: the first loop and the second part. -/
def view (s : Nested × Y) : ModePhase × Y := (s.1.1 1, s.2)

/-- The law of what is seen. -/
def seen (v : ModePhase × Y) : ModePhase × Y := ((N : ℕ) • v.1, A (step N v.1) v.2)

/-- **What is seen has autonomous dynamics.** -/
theorem view_autonomous_law (s : Nested × Y) : view (winding A s) = seen A (view s) := rfl

/-- Every view is one of some state, so `seen` is the only law that will do. -/
theorem view_surjective : Surjective (view (Y := Y)) := fun ⟨φ, y⟩ => by
  obtain ⟨x, rfl⟩ := every_view φ
  exact ⟨(x, y), rfl⟩

/-- **That law cannot be undone.** -/
theorem view_irreversible [Nonempty Y] (hN : 2 ≤ (N : ℕ)) : ¬ Injective (seen A) := fun inj => by
  obtain ⟨a, b, hne, he⟩ := view_cannot_unwind hN 1
  let y := Classical.arbitrary Y
  have : seen A (a.1 1, y) = seen A (b.1 1, (A (step N (b.1 1))).symm (A (step N (a.1 1)) y)) :=
    Prod.ext he (by simp [seen])
  exact hne (congrArg Prod.fst (inj this))

/-! ## Hysteresis -/

/-- The loops wind when the second part stands at `true`, and unwind when it stands at `false`. It changes at each step. -/
def back (N : ℕ+) : Nested × Bool ≃ Nested × Bool :=
  law (N := N) (fun _ => Equiv.boolNot) fun b => if b then wind N else (wind N).symm

/-- **Hysteresis.** There are two states that show the same now. One step ago they showed different things, and one step on they do again. -/
theorem hysteresis (hN : 2 ≤ (N : ℕ)) :
    ∃ s t : Nested × Bool, view s = view t ∧ view ((back N).symm s) ≠ view ((back N).symm t) ∧ view (back N s) ≠ view (back N t) := by
  obtain ⟨a, b, hne, he⟩ := view_cannot_unwind hN 1
  refine ⟨back N (a, false), back N (b, false), Prod.ext he rfl, ?_, ?_⟩
  · rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    exact fun h => hne (congrArg Prod.fst h)
  · have e : ∀ x, back N (back N (x, false)) = (x, false) := fun x => by simp [back, law_apply]
    rw [e, e]
    exact fun h => hne (congrArg Prod.fst h)

end

end DimensionalUnification.Generate

#print axioms DimensionalUnification.Generate.kept_inside
#print axioms DimensionalUnification.Generate.programmable
#print axioms DimensionalUnification.Generate.view_irreversible
#print axioms DimensionalUnification.Generate.hysteresis
