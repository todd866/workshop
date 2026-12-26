import DimensionalUnification.Hangs.Generate

/-!
# A program on a line of independent modes

`Generate` made its layer from nested loops. Those loops are phase-locked to each other: the deeper ones settle all the rest, so together they are
one degree of freedom, and not the endless independent modes of the whole. Its second part was put in from outside. Here both parts are modes of the
one whole, and no mode is locked to another.

Take a **line** of modes, and let the rest of the whole be the **body**. One mode of the line is in view. The body moves by the phase that this mode
shows (`turn`). Then the line is shifted, forwards or back, by how the body stands (`carry`). That is the `law`, and it can be undone.

**When the line is only shifted forwards.**
* `kept_inside`: **the past is kept in the line.** What was shown at step `j` is held, `k` steps later, by the mode `k` places back. No move of the
  body touches it.
* `programmable`: **one law carries out any sequence of moves, without end.** Which sequence it is lies in the modes that are not yet in view.
* `not_in_view`: **what comes into view is not settled by what is seen, nor by all that has gone out.** Two states of the whole agree in both, and
  show different things at the next step. In `Generate` the view did settle it (`Generate.view_autonomous_law`), because the loops there are one
  degree of freedom. So with independent modes the view has no deterministic law for what it will show. `AutonomousView` says what law it can have,
  and `LineShift` gives a view of waves that has one.

**When the body shifts the line back.**
* `hysteresis`: two states show the same now, and showed different things one step before. They show different things one step on. What had gone out
  of view has come back into it.

**The infinite whole is needed.**
* `finite_returns`, `finite_cannot`: with finitely many modes the line is periodic. What comes into view has been in view before, and there are
  sequences that no state of the line shows.
* `whole_has_line`: the prime modes have a line that never closes, and endlessly many modes are left for the body. `onWhole`: so the law is a change
  of the prime whole itself, with nothing added. `whole_winds`: when the line is only shifted forwards, each mode of it takes the phase of the next.

**What is taken.** The law, and which modes make the line. The whole's own evolution does not do this: it rotates each mode by itself, and that
gives no view irreversible dynamics (`AutonomousView.evolution_not_dissipative`). That the body may move by the phase that is shown. A step that
maps energy eigenstates to eigenstates cannot do that: a mode of the body can take the phase shown in place of its own, and cannot be phase-shifted
by it (`EigenstateMaps.permutes_modes`).

**Not shown.** Why some mode has an infinite orbit, which is what the shift comes to for a step that maps energy eigenstates to eigenstates
(`EigenstateMaps`). That space and time are a view of this kind. How little a step can cost. It cannot conserve energy (`EnergyChange`).
-/

namespace DimensionalUnification.LineProgram

open Function DimensionalUnification.Whole

noncomputable section

/-- A phase for each mode of the line, and how the body stands. -/
abbrev Both (ι Y : Type*) := (ι → ModePhase) × Y

variable {ι Y : Type*} [AddCommGroup ι]

/-- The body moves by the phase that the mode in view shows. -/
def turn (A : ModePhase → Y ≃ Y) : Both ι Y ≃ Both ι Y where
  toFun x := (x.1, A (x.1 0) x.2)
  invFun x := (x.1, (A (x.1 0)).symm x.2)
  left_inv x := by simp
  right_inv x := by simp

/-- The line moves by how the body stands: `g` modes on, along `u`. -/
def carry (u : ι) (g : Y → ℤ) : Both ι Y ≃ Both ι Y where
  toFun x := (fun i => x.1 (i + g x.2 • u), x.2)
  invFun x := (fun i => x.1 (i - g x.2 • u), x.2)
  left_inv x := by simp
  right_inv x := by simp

/-- **The law**: the body moves by what is shown, and then the line by how the body stands. It can be undone, whatever the moves are. -/
def law (u : ι) (A : ModePhase → Y ≃ Y) (g : Y → ℤ) : Both ι Y ≃ Both ι Y := (turn A).trans (carry u g)

theorem law_apply (u : ι) (A : ModePhase → Y ≃ Y) (g : Y → ℤ) (x : Both ι Y) :
    law u A g x = (fun i => x.1 (i + g (A (x.1 0) x.2) • u), A (x.1 0) x.2) := rfl

/-- The law in which the line goes on by one mode at every step. -/
abbrev winding (u : ι) (A : ModePhase → Y ≃ Y) : Both ι Y ≃ Both ι Y := law u A fun _ => 1

/-- What the mode in view shows at each of the first `m` steps, when the line only goes on. -/
def shows (u : ι) (l : ι → ModePhase) (m : ℕ) : List ModePhase := (List.range m).map fun j => l (j • u)

/-- The moves that a list of phases calls for, one after another. -/
def moves (A : ModePhase → Y ≃ Y) (cs : List ModePhase) (y : Y) : Y := cs.foldl (fun y c => A c y) y

/-- After `m` steps the line has gone on by `m` modes, and the body has made the moves that were shown. -/
theorem runs (u : ι) (A : ModePhase → Y ≃ Y) (l : ι → ModePhase) (y : Y) (m : ℕ) :
    (winding u A)^[m] (l, y) = (fun i => l (i + m • u), moves A (shows u l m) y) := by
  induction m with
  | zero => simp [shows, moves]
  | succ m ih =>
    rw [iterate_succ_apply', ih, law_apply]
    refine Prod.ext (funext fun i => ?_) ?_
    · show l (i + (1 : ℤ) • u + m • u) = l (i + (m + 1) • u)
      rw [one_zsmul, succ_nsmul]
      congr 1
      abel
    · show A (l (0 + m • u)) (moves A (shows u l m) y) = moves A (shows u l (m + 1)) y
      simp only [zero_add, shows, moves, List.range_succ, List.map_append, List.map_cons, List.map_nil, List.foldl_append,
        List.foldl_cons, List.foldl_nil]

/-- **The history is kept in the line.** What the mode in view showed at step `j` is held, `k` steps later, by the mode `k` places back. -/
theorem kept_inside (u : ι) (A : ModePhase → Y ≃ Y) (l : ι → ModePhase) (y : Y) (j k : ℕ) :
    ((winding u A)^[j + k] (l, y)).1 (-(k • u)) = l (j • u) := by
  rw [runs]
  show l (-(k • u) + (j + k) • u) = l (j • u)
  rw [add_nsmul]
  congr 1
  abel

/-- The modes of a line that never closes stand in any way at all, each by itself. -/
theorem any_line {u : ι} (hu : Injective fun k : ℤ => k • u) (f : ℤ → ModePhase) (l₀ : ι → ModePhase) :
    ∃ l : ι → ModePhase, (∀ k : ℤ, l (k • u) = f k) ∧ ∀ i, (∀ k : ℤ, k • u ≠ i) → l i = l₀ i := by
  classical
  refine ⟨fun i => if h : ∃ k : ℤ, k • u = i then f h.choose else l₀ i, fun k => ?_, fun i hi => ?_⟩
  · have h : ∃ k' : ℤ, k' • u = k • u := ⟨k, rfl⟩
    show (if h : ∃ k' : ℤ, k' • u = k • u then f h.choose else l₀ (k • u)) = f k
    rw [dite_eq_left h]
    exact congrArg f (hu h.choose_spec)
  · show (if h : ∃ k : ℤ, k • u = i then f h.choose else l₀ i) = l₀ i
    exact dite_eq_right fun ⟨k, hk⟩ => hi k hk

/-- **One law, any list of moves, without end.** For each list `c` there is a state of the line with which the law makes those moves, wherever
the body starts. -/
theorem programmable {u : ι} (hu : Injective fun k : ℤ => k • u) (A : ModePhase → Y ≃ Y) (c : ℕ → ModePhase) :
    ∃ l : ι → ModePhase, ∀ (y : Y) (m : ℕ), ((winding u A)^[m] (l, y)).2 = moves A ((List.range m).map c) y := by
  obtain ⟨l, hl, -⟩ := any_line hu (fun k => c k.toNat) fun _ => 0
  refine ⟨l, fun y m => ?_⟩
  rw [runs]
  show moves A ((List.range m).map fun j => l (j • u)) y = _
  congr 1
  refine List.map_congr_left fun j _ => ?_
  have h := hl j
  rw [natCast_zsmul] at h
  simpa using h

/-- **What comes into view is not settled by what is seen, nor by what has gone out.** Two states agree in the mode in view, in every mode that
has gone out and in the body. They show different things at the next step. -/
theorem not_in_view {u : ι} (hu : Injective fun k : ℤ => k • u) (A : ModePhase → Y ≃ Y) (y : Y) {a b : ModePhase} (hab : a ≠ b) :
    ∃ l l' : ι → ModePhase, (∀ k : ℤ, k ≤ 0 → l (k • u) = l' (k • u)) ∧
      (winding u A (l, y)).1 0 ≠ (winding u A (l', y)).1 0 := by
  obtain ⟨l, hl, -⟩ := any_line hu (fun k => if k = 1 then a else 0) fun _ => 0
  obtain ⟨l', hl', -⟩ := any_line hu (fun k => if k = 1 then b else 0) fun _ => 0
  refine ⟨l, l', fun k hk => ?_, ?_⟩
  · rw [hl, hl', ite_eq_right (by omega), ite_eq_right (by omega)]
  · show l (0 + (1 : ℤ) • u) ≠ l' (0 + (1 : ℤ) • u)
    rw [zero_add, hl, hl', ite_eq_left rfl, ite_eq_left rfl]
    exact hab

/-- **Hysteresis.** Let the body send the line back and on in turn. Two states show the same now, with the body the same. They showed different
things one step before, and they show different things one step on. -/
theorem hysteresis {u : ι} (hu : u ≠ 0) (f : Y ≃ Y) (g : Y → ℤ) {y : Y} (hy : g y = -1) (hf : g (f y) = 1) {a b : ModePhase}
    (hab : a ≠ b) :
    ∃ x x' : Both ι Y, x.1 0 = x'.1 0 ∧ x.2 = x'.2 ∧
      ((law u (fun _ => f) g).symm x).1 0 ≠ ((law u (fun _ => f) g).symm x').1 0 ∧
      (law u (fun _ => f) g x).1 0 ≠ (law u (fun _ => f) g x').1 0 := by
  classical
  refine ⟨(update (fun _ => 0) u a, y), (update (fun _ => 0) u b, y), ?_, rfl, ?_, ?_⟩
  · show update (fun _ => (0 : ModePhase)) u a 0 = update (fun _ => (0 : ModePhase)) u b 0
    rw [update_of_ne (Ne.symm hu), update_of_ne (Ne.symm hu)]
  · show update (fun _ => (0 : ModePhase)) u a (0 - g y • u) ≠ update (fun _ => (0 : ModePhase)) u b (0 - g y • u)
    rw [hy]
    simpa using hab
  · show update (fun _ => (0 : ModePhase)) u a (0 + g (f y) • u) ≠ update (fun _ => (0 : ModePhase)) u b (0 + g (f y) • u)
    rw [hf]
    simpa using hab

/-! ## The infinite whole is needed -/

/-- With finitely many modes the line closes: what comes into view has been in view before. -/
theorem finite_returns [Finite ι] (u : ι) : ∃ n, 0 < n ∧ ∀ (l : ι → ModePhase) (j : ℕ), l ((j + n) • u) = l (j • u) :=
  ⟨addOrderOf u, addOrderOf_pos u, fun l j => by rw [add_nsmul, addOrderOf_nsmul_eq_zero, add_zero]⟩

/-- **The infinite whole is needed.** With finitely many modes there are lists that no state of the line shows. -/
theorem finite_cannot [Finite ι] (u : ι) {a b : ModePhase} (hab : a ≠ b) :
    ∃ c : ℕ → ModePhase, ∀ l : ι → ModePhase, ∃ m, shows u l m ≠ (List.range m).map c := by
  obtain ⟨n, hn, h⟩ := finite_returns u
  refine ⟨fun j => if j = 0 then a else b, fun l => ⟨n + 1, fun e => ?_⟩⟩
  have e' := List.map_inj_left.1 e
  have h0 : l (0 • u) = a := by simpa using e' 0 (List.mem_range.2 (by omega))
  have hn' : l (n • u) = b := by simpa [hn.ne'] using e' n (List.mem_range.2 (by omega))
  have hr := h l 0
  rw [zero_add] at hr
  exact hab (h0.symm.trans (hr.symm.trans hn'))

/-! ## On the prime whole -/

/-- The modes of the whole that are not on the line. -/
abbrev Body (e : ℤ ↪ Nat.Primes) := {p : Nat.Primes // p ∉ Set.range e} → ModePhase

open Classical in
/-- A line of prime modes, with all the other modes as the body: the two parts are the one whole. -/
def split (e : ℤ ↪ Nat.Primes) : State ≃ Both ℤ (Body e) where
  toFun θ := (fun k => θ (e k), fun p => θ p)
  invFun x := fun p => if h : p ∈ Set.range e then x.1 h.choose else x.2 ⟨p, h⟩
  left_inv θ := by
    funext p
    by_cases h : p ∈ Set.range e
    · simp only [dite_eq_left h]
      exact congrArg θ h.choose_spec
    · simp only [dite_eq_right h]
  right_inv x := by
    refine Prod.ext (funext fun k => ?_) (funext fun p => ?_)
    · have h : e k ∈ Set.range e := ⟨k, rfl⟩
      simp only [dite_eq_left h]
      exact congrArg x.1 (e.injective h.choose_spec)
    · simp only [dite_eq_right p.2]

theorem split_symm_line (e : ℤ ↪ Nat.Primes) (x : Both ℤ (Body e)) (k : ℤ) : (split e).symm x (e k) = x.1 k := by
  have h : e k ∈ Set.range e := ⟨k, rfl⟩
  have h' : (split e).symm x (e k) = x.1 h.choose := dite_eq_left h
  rw [h', e.injective h.choose_spec]

/-- **The law as a change of the prime whole itself.** Nothing is added to the whole. -/
def onWhole (e : ℤ ↪ Nat.Primes) (A : ModePhase → Body e ≃ Body e) (g : Body e → ℤ) : State ≃ State :=
  (split e).trans ((law (1 : ℤ) A g).trans (split e).symm)

/-- When the line only goes on, each mode of it takes the phase of the next. -/
theorem whole_winds (e : ℤ ↪ Nat.Primes) (A : ModePhase → Body e ≃ Body e) (θ : State) (k : ℤ) :
    onWhole e A (fun _ => 1) θ (e k) = θ (e (k + 1)) := by
  show (split e).symm (law (1 : ℤ) A (fun _ => 1) (split e θ)) (e k) = _
  rw [split_symm_line]
  show θ (e (k + (1 : ℤ) • (1 : ℤ))) = _
  simp

/-- **The prime modes have a line that never closes**, and endlessly many modes are left for the body. -/
theorem whole_has_line : ∃ e : ℤ ↪ Nat.Primes, Infinite {p : Nat.Primes // p ∉ Set.range e} := by
  obtain ⟨E⟩ : Nonempty (ℤ ⊕ ℕ ≃ Nat.Primes) := nonempty_equiv_of_countable
  refine ⟨⟨fun k => E (Sum.inl k), fun a b h => Sum.inl_injective (E.injective h)⟩, ?_⟩
  refine Infinite.of_injective (fun n : ℕ => ⟨E (Sum.inr n), ?_⟩) fun a b h => ?_
  · rintro ⟨k, hk⟩
    exact Sum.inl_ne_inr (E.injective hk)
  · exact Sum.inr_injective (E.injective (congrArg Subtype.val h))

end

end DimensionalUnification.LineProgram

#print axioms DimensionalUnification.LineProgram.kept_inside
#print axioms DimensionalUnification.LineProgram.programmable
#print axioms DimensionalUnification.LineProgram.not_in_view
#print axioms DimensionalUnification.LineProgram.hysteresis
#print axioms DimensionalUnification.LineProgram.finite_cannot
#print axioms DimensionalUnification.LineProgram.whole_winds
#print axioms DimensionalUnification.LineProgram.whole_has_line
