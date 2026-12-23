import DimensionalUnification.Hangs.Program

/-!
# The layer between the whole and a view of it

The whole and what is seen of it are joined by a program, not by an equation. A program chooses each step by what it finds and by what has gone
before. This file asks what such a layer has to keep. What it keeps and later forgets costs heat (Landauer, 1961). So the most efficient layer
keeps no more than it has to.

A `Layer` has moves, each of which the whole can undo, and a `rule` that picks the next one from the history and the state.

* `loses_nothing`: **whatever the rule, a step that writes down its choice loses nothing.**
* `never_returns`: and then it never comes back to where it was. So the layer has a direction, though each of its moves can be undone.
* `free_iff`: **the choice need not be written down exactly when it can be read back from the result.** Then the step loses nothing by itself, and
  there is nothing to forget and nothing to pay.

So a direction comes from what cannot be read back. The most efficient layer writes down that and nothing else.

**Winding by what is found.** `byView d` winds the nested loops of `Program` twice or three times, by what the loop `d` shows.
* `byView_chooses`: the choice does depend on what is found.
* `byView_must_write`: it cannot be read back. Two states that were wound differently end up the same. So this layer has to write.

**What is taken.** That each move can be undone by the whole. The cost of forgetting is cited and is not worked out here.

**What is not shown.** That space and time are a view of this kind. That Einstein's equation is what such a view sees when nothing is wasted: in
the core that is shown for horizons (`einstein_iff_nothing_wasted`), and nothing here is joined to it. Which layer nature has.
-/

namespace DimensionalUnification.Translate

open Function DimensionalUnification.Program
open DimensionalUnification.Whole DimensionalUnification.S0 DimensionalUnification.WholeRecord

/-- **A layer**: moves that can be undone, and a rule that picks the next one from the history and the state. -/
structure Layer (X C : Type*) where
  act : C → X ≃ X
  rule : List C → X → C

namespace Layer

variable {X C : Type*} (L : Layer X C)

/-- One step: pick a move, write the choice down, and make the move. -/
def step (s : List C × X) : List C × X := (L.rule s.1 s.2 :: s.1, L.act (L.rule s.1 s.2) s.2)

/-- **A step that writes down its choice loses nothing.** -/
theorem loses_nothing : Injective L.step := by
  rintro ⟨h, x⟩ ⟨k, y⟩ e
  simp only [step, Prod.mk.injEq, List.cons.injEq] at e
  obtain ⟨⟨hc, rfl⟩, hx⟩ := e
  rw [hc] at hx
  rw [(L.act _).injective hx]

theorem history_grows (k : ℕ) (s : List C × X) : (L.step^[k] s).1.length = s.1.length + k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply', step, List.length_cons, ih, add_assoc]

/-- **It never comes back** to where it was. -/
theorem never_returns {k : ℕ} {s : List C × X} (h : L.step^[k] s = s) : k = 0 := by
  have := L.history_grows k s
  rw [h] at this
  omega

/-- **What can be read back need not be written down**, and only that. After the history `h`, the step loses nothing by itself exactly when its
choice can be read from its result. -/
theorem free_iff (h : List C) :
    Injective (fun x => L.act (L.rule h x) x) ↔ ∃ back : X → C, ∀ x, back (L.act (L.rule h x) x) = L.rule h x := by
  constructor
  · intro inj
    rcases isEmpty_or_nonempty X with _ | _
    · exact ⟨fun x => isEmptyElim x, fun x => isEmptyElim x⟩
    · exact ⟨fun y => L.rule h (invFun (fun x => L.act (L.rule h x) x) y), fun x => congrArg _ (leftInverse_invFun inj x)⟩
  · rintro ⟨back, hb⟩ x y e
    have hc : L.rule h x = L.rule h y := by rw [← hb x, ← hb y]; exact congrArg back e
    simp only [hc] at e
    exact (L.act _).injective e

end Layer

/-! ## Winding by what is found -/

open Classical in
/-- Wind twice if the loop `d` stands at its start, and three times if not. -/
noncomputable def byView (d : ℕ+) : Layer Nested ℕ+ := ⟨wind, fun _ x => if x.1 d = 0 then 2 else 3⟩

theorem line_zero (d : ℕ+) : (line 0).1 d = 0 := by simp [line]

/-- A state in which the loop `d` stands at its start and the loop inside it does not. -/
noncomputable def hidden (d : ℕ+) : Nested := line (2 * Real.pi * (d : ℕ))

theorem hidden_start (d : ℕ+) : (hidden d).1 d = 0 := by
  have : ((d : ℕ) : ℝ) ≠ 0 := by exact_mod_cast d.ne_zero
  simp [hidden, line, this]

/-- The state that three windings take to where two take `hidden`. -/
noncomputable def other (d : ℕ+) : Nested := (wind 3).symm (wind 2 (hidden d))

theorem other_not_start (d : ℕ+) : (other d).1 d ≠ 0 := by
  have hd : ((d : ℕ) : ℝ) ≠ 0 := by exact_mod_cast d.ne_zero
  have e : (other d).1 d = ((4 * Real.pi / 3 : ℝ) : ModePhase) := by
    change (2 : ℕ) • (((2 * Real.pi * (d : ℕ)) / ((3 * d : ℕ+) : ℕ) : ℝ) : ModePhase) = _
    rw [← AddCircle.coe_nsmul]
    congr 1
    push_cast
    rw [nsmul_eq_mul]
    field_simp
    norm_num
  rw [e, Ne, AddCircle.coe_eq_zero_iff]
  rintro ⟨n, hn⟩
  rw [zsmul_eq_mul] at hn
  have h : (n : ℝ) * 3 = 2 := by
    have := Real.pi_ne_zero
    field_simp at hn
    linarith
  have : n * 3 = 2 := by exact_mod_cast h
  omega

/-- **The choice depends on what is found.** -/
theorem byView_chooses (d : ℕ+) (h : List ℕ+) : (byView d).rule h (hidden d) = 2 ∧ (byView d).rule h (other d) = 3 := by
  simp [byView, hidden_start, other_not_start]

/-- **This layer has to write.** Two states that are wound differently end up the same, so the choice cannot be read back. -/
theorem byView_must_write (d : ℕ+) (h : List ℕ+) :
    ¬ ∃ back : Nested → ℕ+, ∀ x, back ((byView d).act ((byView d).rule h x) x) = (byView d).rule h x := by
  rintro ⟨back, hb⟩
  have h1 := hb (hidden d)
  have h2 := hb (other d)
  rw [(byView_chooses d h).1] at h1
  rw [(byView_chooses d h).2] at h2
  have e : (byView d).act 3 (other d) = (byView d).act 2 (hidden d) := (wind 3).apply_symm_apply _
  rw [e, h1] at h2
  exact absurd h2 (by decide)

end DimensionalUnification.Translate

#print axioms DimensionalUnification.Translate.Layer.loses_nothing
#print axioms DimensionalUnification.Translate.Layer.free_iff
#print axioms DimensionalUnification.Translate.byView_must_write
