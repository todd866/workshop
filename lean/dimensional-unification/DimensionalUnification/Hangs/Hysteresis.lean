import DimensionalUnification.Whole

/-!
# Programs of many and changing dimensions, on a whole where every step can be undone

"The key moving forward is we need to figure out how to define [high and] variable dimensional programs that run on a reversible substrate via
hysteresis." (Author, 23 December 2026.)

The substrate is the prime whole. A **relation** is an integer combination `k` of phases, over as many modes as we like, and `relPhase θ k` is its
value: a generalised relative phase. By unique factorisation every relation drifts. A **lock** (`Lock`) is a phase lock made by a reversible
exchange with one other mode, `r`: the relation takes the phase that `r` had, and `r` stores the old value of the relation. A **program** is a stack
of locks. It says which relations are locked now. Locking adds one, and releasing takes the last one off.

**Every step can be undone.**
* `act_act`: a lock is an involution, a reflection of the whole. `measurePreserving_act`: it preserves the measure of the whole.
* `no_free_lock`: so there is no phase locking for free. By Liouville's theorem, as much of the whole has a relation in a given window after a
  change as before it.

**The dimension is high, and it changes.**
* `all_held`: with a fresh mode for each lock, all the relations of the stack are locked at once.
* `dimension_eq`: the **dimension** is the number of modes in play less the number of independent relations locked. Each lock takes it down by one,
  and each release puts it up by one. `settled`: what a lock takes away is one mode, which the others now settle.
* `any_dimension`: on `N + 1` modes there is a program with any dimension from `N + 1` down to `1`, and `N` is as large as we like.
* `holds`: **a dimension that goes out of view is not lost.** The fresh mode stores it.

**Hysteresis.**
* `hysteresis`: two states look the same in every mode but the one that stores the past. Release, and they look different.
* `view_cannot_undo`: no function of the other modes gives the past back.
* `loop_closes_iff`, `loop_opens`: lock, let the whole evolve, release. The loop stays open.
* `held_through`: a relation can be locked against any perturbation, for as long as there are fresh modes. `reused_mode_fails`: each serves once.
  `always_room`: the infinite whole has them without end.

**It folds like a protein, with one difference.** "[T]his problem of how does a universe fold up into a three-dimensional whole follows very similar
principles to protein folding." (Author, 23 December 2026.) Both are one whole, with many readings of it that each want a value.
* `can_all_hold`: relations can all have what they want exactly when the values respect every dependence among them. For a protein's folds that is
  `ManyFolds.reachable_iff` in nine-fourths, and there such a pattern is one motion away, which leaves the folds already as wanted alone
  (`OneMove.one_move`).
* `half_a_turn`: **and then it is never more than half a turn away**, all modes turning together, however many patterns there are. The folds are not
  three-dimensional and are not made one after another. "[T]hey're abstract high-dimensional folds that happen in reversible space, upstream of space-time,
  and therefore don't experience time" (Author, 23 December 2026). So the steps of a search that goes fold by fold are not
  time. Time is counted in what is written, and a pattern that is not written adds none.
* `let_go_or_go_up`: **if they cannot, the fewest that have to be given up are the fewest that need a new mode.** This is one theorem for both. A
  protein's own modes are limited, so its best state gives some folds up. It too is one motion away (`OneMove.reopen`).
* `never_stuck`: the prime whole always has a new mode. With one for each relation, any pattern can be had, with none given up. Each new mode that is
  used is a record, and by the core's axioms area bounds records and energy pays for them.

* `flow_turns`, `flow_turns_near`: **and the whole's own evolution makes that move.** From any state, it brings any relations as near the values they
  are to have as we like, and does so again after any time. This is Kronecker for the infinite torus (`Whole.dense_flow_tail`), which holds because
  distinct primes have independent logarithms. So nothing has to steer the modes, no start is trapped, and the vastness of the pattern space is no
  obstacle: what is far in patterns is not far in phase.

What an outside clock reads while a protein is open is another matter: it counts the clock's own records.

**Why this is the shape of intelligence** (the author, 23 December 2026): "if you load up enough patterns in reversible space, then the solution to a
complex problem just presents itself. Intelligence emerges from high-dimensional coherent systems resisting decoherence." Here that is three theorems
already proved and one count. The patterns are passed through for nothing while nothing is read (`Whole.visits_after`, `no_free_lock`: a measure-preserving
change brings no more of the whole into a window than was there). Their number is exponential in the modes and the price of holding relations is linear in
them (`patterns_card`, `dimension_eq`). And what is wanted is reached from anywhere, so no search is needed to find it (`flow_turns`). What ends it is
reading: each lock uses up a mode that is then a record, and a mode once read serves no second lock (`reused_mode_fails`), so **the modes still unread are
the whole capacity to solve**. Keeping them unread is what resisting decoherence means here. **And what the exponent of a hard job is a cost in.** The author, 23 December 2026, on the `9/4` of the *BioSystems* work: "yes, the problem
calculates itself in like 9/4 steps, exponential, but if it's revolving in reversible space, then the 9/4 isn't really a barrier in terms of time, or, you
know, maybe in terms of like energy, how much energy you have to load up, for sure. But it's only really leaking through in terms of the degrees of freedom
of the macro scale dynamics of turbulence." So an exponent counts patterns, and by the count above a pattern space of size `L ^ m` is held by `m` modes,
whose loading costs the logarithm of their product (`load_cost`, with `cost_empty`: a quantum in a fresh mode `r` costs `log r`). The exponent is therefore
paid in energy and in modes, not in steps of a clock, since nothing is read while the patterns are passed through. Where it shows is the count of modes that
the macroscopic motion needs, which is what the turbulence exponent measures.

**The same exponent on the two sides** (the author, 23 December 2026): "Irreversible 9/4 = time/energy. Reversible 9/4 = geometry. And so in turbulence,
where the 9/4 stuff is happening reversibly, you get a Kolmogorov exponent of 9 on 4 that describes the geometry of turbulence." Here that is one identity.
A whole cut to `R ^ (3/4)` windows across in each of three directions has `R ^ (9/4)` windows in all (`windows_pow`, `windows_pow_three`) — modes, not
patterns, since the patterns in them are that many times more numerous again. Read upstream of registration that number is the shape of the cut, three
directions each to the three-quarter power, and no clock appears in it. Read downstream the same number is the cost: one quantum in each of that many modes
takes at least `R ^ (9/4)` times `log 2` (`load_at_least` with `load_cost`), proportional to the count and not to its logarithm, so the exponent is
unchanged between the two readings. With `R` the Reynolds number and `R ^ (3/4)` the inertial range across one direction, the count is the standard number
of degrees of freedom of a three-dimensional turbulent flow, which is the macroscopic count premise 41 left open. The record's own step count in three dimensions carries the same `3/4`
(`CancellationMeet.recordTimeExp` in nine-fourths). They are two records of one whole whose exponent is 9/4, and records join only in the whole
(`WholeJoin.never_translates`): no rule carries the turbulence count to the arithmetic one, and none is wanted.

Not shown: what recognises the pattern that has presented
itself, which is the writing threshold of premises 20 and 27.

**What is still wanting.** The evolution comes near and keeps coming near; it is a lock that makes a value exact and keeps it
(`Lock.held`, `all_held`). A lock sets the relation to the phase a mode not yet read was holding, so **a fold installs only a value that some unread
mode already holds**: the pattern is matched, not computed. Which moment is taken is premise 20, a threshold on what lines up; that a system is held
where it writes at its best is premise 27. Neither is derived here, and nothing here says how near the evolution must come before a lock is made.

**What it takes to last.** One lock fixes a relation, and the evolution then carries it off at a constant frequency (`relPhase_flow`).
* `lasts`: so it stays in a window for the width of the window over that frequency, and then it takes another fresh mode to put it back.
* `not_for_good`: the frequency is never zero, by unique factorisation. No relation stays locked by itself for ever.
* `drift_lower_bound`: a relation is a ratio of two whole numbers, and if neither is more than `N` it drifts by at least `1 / N`. So lasting takes
  big numbers: a few fast modes, or many slow ones. Two primes up to `37` drift by at least `1 / 37`.
* `slow_lock`: **many slow ones do it well.** On any `n` modes there is a relation that takes each at most once, with a frequency of no more than
  the sum of theirs over `2 ^ n - 1`. On the twelve primes up to `37` the slowest is `2 · 11 · 19 · 29 = 12122` to `17 · 23 · 31 = 12121`. It joins
  seven modes.
* `as_long_as_you_like`: so with enough modes, one lock lasts for as long as you like.

**What pays for it.** Each lock uses up a fresh mode, which is a record. By the core's axioms energy pays for records, and area bounds them.
* `price`: to keep a relation in a window for the length `T` takes at least `T` times its frequency over the width of the window, in locks.
  `enough`: twice that will do.
* `budget`: so with a set amount of record to spend, what lasts has a frequency no greater than something in proportion to it.
* `same_record`: for a set energy that amount does not depend on Newton's constant, which only says how much area goes with it. For a set area it
  goes as `1 / G`.

**What a lock costs.** The lock moves the quanta of the modes as well (`move`, `same_wave`), so its energy is not put in. It follows.
* `cost`: it is the difference of the occupation numbers of the fresh mode and of the mode that is moved, times the detuning of the relation and the
  fresh mode.
* `free_iff`: so a lock costs no energy exactly when those two occupation numbers are equal. `cost_empty`: an empty fresh mode takes over the quanta
  of the other, each at its own frequency, `log r`, less that of the relation. So the slow fresh modes are the cheap ones, there are only so many of
  them, and the next one costs more.
* `equal_occupation`: at equal occupation no quanta move, and the lock is possible whatever the others have. Then the cost is that of filling the
  fresh mode.
* `always_possible_iff_swap`: **where energy is never negative, a lock on a relation of several modes is not possible for every wave.** Only the
  exchange of two single modes is. `possible`: it is possible for the waves whose modes have quanta enough. So a program runs on modes that are
  excited, and to keep them so takes energy.
* `nearly_possible`: **and it is only a matter of energy.** Put `N` more quanta in each mode of the lock. That multiplies every wave by one phase
  (`relPhase_lift`), and the fraction of the state for which the lock is not possible goes to zero as `N` grows. It takes `N` times the sum of the
  frequencies of those modes (`frequency_lift`).

**They compute.**
* `universal_law`: let a lock be controlled by other modes (`controlled`). Then **one fixed law, made of such locks, computes every Boolean function
  of `n` yes-or-no readings.** Which function it computes lies in the state of the fresh modes, and not in the law. They are a lookup table: one
  fresh mode for each answer.

**What is known already.** Reversible computing by controlled exchanges, with ancillas for what is not wanted, is Fredkin and Toffoli (1982) and
Bennett (1973). What is added is that the exchanges are relations between modes of the prime whole, and that the dimension of what is locked is part
of the program.

**What is taken.** A coupling that makes the locks. The whole's own evolution rotates each mode by itself and makes none. Given a coupling, which
locks are made follows (`CoupledOscillators.coupled_motion`). That fresh modes stand ready: by
`no_free_lock` that has a price. The stack is released from the top.

**What is not shown.** Which programs come about by themselves, how much record one fresh mode takes (`b`), and where the energy comes from. The
programs above are for the whole with winding numbers of both signs. With energy never negative, one lock comes as near to that as we like, at a
price in energy. How fast it gets near is not worked out, nor how much energy a long program takes in all.
-/

namespace DimensionalUnification.Hysteresis

open MeasureTheory Function Finsupp
open DimensionalUnification.Whole

noncomputable section

/-- An integer combination of the phases of the modes. -/
abbrev Relation := Nat.Primes →₀ ℤ

/-- The value of a relation: a generalised relative phase. -/
def relPhase (θ : State) : Relation →ₗ[ℤ] ModePhase := linearCombination ℤ θ

@[simp] theorem relPhase_single (θ : State) (p : Nat.Primes) (z : ℤ) : relPhase θ (single p z) = z • θ p := linearCombination_single ..

theorem relPhase_eq (θ : State) (k : Relation) : relPhase θ k = ∑ p ∈ k.support, k p • θ p := linearCombination_apply ..

theorem relPhase_add (θ φ : State) (k : Relation) : relPhase (θ + φ) k = relPhase θ k + relPhase φ k := by
  simp only [relPhase_eq, Pi.add_apply, smul_add, Finset.sum_add_distrib]

theorem continuous_relPhase (k : Relation) : Continuous fun θ => relPhase θ k := by
  simp only [relPhase_eq]
  exact continuous_finsetSum _ fun p _ => (continuous_zsmul _).comp (continuous_apply p)

/-- **THEOREM** (no free lock). A change that preserves the measure of the whole brings no more of it into a window of a relation than was there. -/
theorem no_free_lock {T : State → State} (hT : MeasurePreserving T haar haar) (k : Relation) {A : Set ModePhase} (hA : MeasurableSet A) :
    haar {θ | relPhase (T θ) k ∈ A} = haar {θ | relPhase θ k ∈ A} :=
  hT.measure_preimage ((continuous_relPhase k).measurable hA).nullMeasurableSet

/-! ## A lock -/

/-- Lock the relation `k` to the mode `r`, by moving the mode `q`. -/
structure Lock where
  k : Relation
  q : Nat.Primes
  r : Nat.Primes
  moves : k q = 1
  apart : k r = 0

namespace Lock

variable (L : Lock)

theorem ne : L.q ≠ L.r := fun h => by have := L.moves; rw [h, L.apart] at this; exact zero_ne_one this

/-- How far the relation is ahead of the mode that it is to be locked to. -/
def off (θ : State) : ModePhase := relPhase θ L.k - θ L.r

/-- The exchange. -/
def act (θ : State) : State := θ + (Pi.single L.r (L.off θ) - Pi.single L.q (L.off θ))

theorem act_q (θ : State) : L.act θ L.q = θ L.q - L.off θ := by simp [act, L.ne, sub_eq_add_neg]

/-- **What goes out of view is stored.** The fresh mode has the old value of the relation. -/
theorem holds (θ : State) : L.act θ L.r = relPhase θ L.k := by simp [act, L.ne.symm, off]

theorem act_other {s : Nat.Primes} (hq : s ≠ L.q) (hr : s ≠ L.r) (θ : State) : L.act θ s = θ s := by simp [act, hq, hr]

/-- What the exchange does to any relation. -/
theorem relPhase_act (θ : State) (m : Relation) : relPhase (L.act θ) m = relPhase θ m + (m L.r - m L.q) • L.off θ := by
  have h : ∀ (p : Nat.Primes) (x : ModePhase), relPhase (Pi.single p x) m = m p • x := fun p x => by
    rw [relPhase_eq]
    by_cases hp : p ∈ m.support
    · rw [Finset.sum_eq_single_of_mem p hp fun s _ hs => by rw [Pi.single_eq_of_ne hs, smul_zero], Pi.single_eq_same]
    · rw [Finset.sum_eq_zero fun s hs => by rw [Pi.single_eq_of_ne (by rintro rfl; exact hp hs), smul_zero], notMem_support_iff.1 hp, zero_smul]
  have e : (Pi.single L.r (L.off θ) - Pi.single L.q (L.off θ) : State) = Pi.single L.r (L.off θ) + Pi.single L.q (-L.off θ) := by
    rw [Pi.single_neg, sub_eq_add_neg]
  rw [act, relPhase_add, e, relPhase_add, h, h, sub_smul, smul_neg, sub_eq_add_neg]

/-- The relation now stands where the fresh mode stood. -/
theorem held (θ : State) : relPhase (L.act θ) L.k = θ L.r := by rw [relPhase_act, L.moves, L.apart, off]; simp

/-- A relation that has neither mode does not change. -/
theorem undisturbed {m : Relation} (hq : m L.q = 0) (hr : m L.r = 0) (θ : State) : relPhase (L.act θ) m = relPhase θ m := by
  rw [relPhase_act, hq, hr]; simp

theorem off_act (θ : State) : L.off (L.act θ) = -L.off θ := by rw [off, held, holds, off, neg_sub]

/-- **THEOREM.** A lock is an involution. -/
theorem act_act (θ : State) : L.act (L.act θ) = θ := by
  conv_lhs => rw [act, off_act, act]
  simp only [Pi.single_neg]; abel

theorem act_add (θ φ : State) : L.act (θ + φ) = L.act θ + L.act φ := by
  have : L.off (θ + φ) = L.off θ + L.off φ := by simp only [off, relPhase_add, Pi.add_apply]; abel
  simp only [act, this, Pi.single_add]; abel

theorem continuous_act : Continuous L.act := by
  have h : Continuous L.off := (continuous_relPhase L.k).sub (continuous_apply L.r)
  have hs : ∀ p : Nat.Primes, Continuous fun θ => (Pi.single p (L.off θ) : State) := fun p => (continuous_single p).comp h
  exact continuous_id.add ((hs L.r).sub (hs L.q))

/-- A lock as a reversible change of the whole. -/
def equiv : State ≃ₜ+ State where
  toFun := L.act
  invFun := L.act
  left_inv := L.act_act
  right_inv := L.act_act
  map_add' := L.act_add
  continuous_toFun := L.continuous_act
  continuous_invFun := L.continuous_act

theorem measurePreserving_act : MeasurePreserving L.act haar haar := by
  have := ContinuousAddEquiv.isAddHaarMeasure_map haar L.equiv
  exact ⟨L.continuous_act.measurable, Measure.isAddHaarMeasure_eq_of_isProbabilityMeasure (haar.map L.equiv) haar⟩

/-- **THEOREM** (what a lock takes away). To fix the relation at `h` is to let the other modes settle `q`. -/
theorem settled (θ : State) (h : ModePhase) : relPhase θ L.k = h ↔ θ L.q = h - relPhase θ (L.k - single L.q 1) := by
  rw [map_sub, relPhase_single, one_smul, sub_sub_eq_add_sub, eq_sub_iff_add_eq, add_comm h, add_left_cancel_iff]

/-! ## Hysteresis -/

theorem exists_phase_ne_zero : ∃ x : ModePhase, x ≠ 0 := by
  refine ⟨((Real.pi : ℝ) : ModePhase), fun h => ?_⟩
  obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff _).mp h
  rw [zsmul_eq_mul] at hk
  have h1 : (k : ℝ) * 2 = 1 := mul_right_cancel₀ Real.pi_ne_zero (by linarith)
  have h2 : k * 2 = 1 := by exact_mod_cast h1
  omega

/-- **THEOREM** (hysteresis). Two states of the whole that look the same in every mode but the one that stores the past, with the relation locked
alike. Release, and they look different, in a mode that was in view. -/
theorem hysteresis : ∃ θ φ : State, (∀ s, s ≠ L.r → L.act θ s = L.act φ s) ∧ relPhase (L.act θ) L.k = relPhase (L.act φ) L.k ∧
    L.act (L.act θ) L.q ≠ L.act (L.act φ) L.q := by
  obtain ⟨x, hx⟩ := exists_phase_ne_zero
  have t : relPhase (Pi.single L.q x) L.k = x := by
    have := L.settled (Pi.single L.q x) x
    refine this.2 ?_
    rw [Pi.single_eq_same, relPhase_eq, Finset.sum_eq_zero, sub_zero]
    intro s _
    by_cases h : s = L.q
    · subst h; simp [L.moves]
    · rw [Pi.single_eq_of_ne h, smul_zero]
  refine ⟨Pi.single L.q x, 0, fun s hs => ?_, ?_, ?_⟩
  · by_cases h : s = L.q
    · subst h
      rw [act_q, act_q, off, off, t]
      simp [L.ne.symm, relPhase_eq]
    · rw [L.act_other h hs, L.act_other h hs, Pi.single_eq_of_ne h, Pi.zero_apply]
  · rw [held, held, Pi.single_eq_of_ne L.ne.symm, Pi.zero_apply]
  · rw [act_act, act_act, Pi.single_eq_same, Pi.zero_apply]; exact hx

/-- **THEOREM** (the view cannot undo it). No function of the modes other than `r` gives back the old value of the relation. -/
theorem view_cannot_undo : ¬∃ g : ({s // s ≠ L.r} → ModePhase) → ModePhase, ∀ θ, g (fun s => L.act θ s) = relPhase θ L.k := by
  rintro ⟨g, hg⟩
  obtain ⟨θ, φ, same, -, differ⟩ := L.hysteresis
  have h : relPhase θ L.k = relPhase φ L.k := by rw [← hg, ← hg]; exact congrArg g (funext fun s => same s s.2)
  refine differ (congrFun (congrArg L.act (funext fun s => ?_)) L.q)
  by_cases hs : s = L.r
  · rw [hs, holds, holds, h]
  · exact same s hs

/-- Lock, let the whole evolve, and release: by how much the loop fails to close. -/
theorem loop_eq (t : ℝ) (θ : State) :
    L.act (flow t + L.act θ) = flow t + θ + (Pi.single L.r (L.off (flow t)) - Pi.single L.q (L.off (flow t))) := by
  rw [act_add, act_act, act]; abel

/-- **THEOREM.** The loop closes exactly at the values of `t` where the relation has drifted by just what the fresh mode has. -/
theorem loop_closes_iff (t : ℝ) (θ : State) : L.act (flow t + L.act θ) = flow t + θ ↔ L.off (flow t) = 0 := by
  rw [loop_eq, add_eq_left]
  refine ⟨fun h => ?_, fun h => by rw [h]; simp⟩
  simpa [L.ne.symm] using congrFun h L.r

/-- **THEOREM** (the loop stays open). At arbitrarily large `t` there are values at which it does not close. -/
theorem loop_opens (a : ℝ) (θ : State) : ∃ t > a, L.act (flow t + L.act θ) ≠ flow t + θ := by
  obtain ⟨x, hx⟩ := exists_phase_ne_zero
  have hc : Continuous L.off := (continuous_relPhase L.k).sub (continuous_apply L.r)
  obtain ⟨y, hy, t, ht, rfl⟩ := (dense_flow_tail (a + 1)).inter_open_nonempty {y | L.off y ≠ 0} (isOpen_ne_fun hc continuous_const)
    ⟨Pi.single L.r x, by
      have : relPhase (Pi.single L.r x) L.k = 0 := by
        rw [relPhase_eq]
        refine Finset.sum_eq_zero fun s hs => ?_
        rw [Pi.single_eq_of_ne (by rintro rfl; exact mem_support_iff.1 hs L.apart), smul_zero]
      simpa [off, this] using hx⟩
  exact ⟨t, (lt_add_one a).trans_le ht, fun h => hy ((L.loop_closes_iff t θ).1 h)⟩

/-- **THEOREM** (once only). Lock twice with one mode, which is only phase-shifted in between, and the stored value comes back. -/
theorem reused_mode_fails {D : State → State} {b : ModePhase} (hD : ∀ θ, D θ L.r = θ L.r + b) (θ : State) :
    relPhase (L.act (D (L.act θ))) L.k = relPhase θ L.k + b := by rw [held, hD, holds]

end Lock

/-! ## Locked against any perturbation -/

/-- One relation, and a fresh mode for each time it is locked again. -/
structure Holder where
  k : Relation
  q : Nat.Primes
  f : ℕ → Nat.Primes
  moves : k q = 1
  apart : ∀ n, k (f n) = 0
  fresh : Injective f

namespace Holder

variable (H : Holder)

def lock (n : ℕ) : Lock := ⟨H.k, H.q, H.f n, H.moves, H.apart n⟩

/-- Disturb the whole by `K n`, lock again, and go on. -/
def run (K : ℕ → State → State) : ℕ → State → State
  | 0, θ => θ
  | n + 1, θ => (H.lock n).act (K n (run K n θ))

/-- The perturbations may do anything, but the modes not used yet are only phase-shifted, each by a set amount. -/
def Spares (K : ℕ → State → State) (a : ℕ → ℕ → ModePhase) : Prop := ∀ n m, n ≤ m → ∀ θ, K n θ (H.f m) = θ (H.f m) + a n m

/-- The whole's own evolution is such a perturbation. -/
theorem evolution_spares (t : ℕ → ℝ) : H.Spares (fun n θ => flow (t n) + θ) fun n m => flow (t n) (H.f m) :=
  fun n m _ θ => add_comm (flow (t n) (H.f m)) (θ (H.f m))

variable {K : ℕ → State → State} {a : ℕ → ℕ → ModePhase}

theorem run_fresh (hK : H.Spares K a) (θ : State) (n : ℕ) : ∀ m, n ≤ m → H.run K n θ (H.f m) = θ (H.f m) + ∑ j ∈ Finset.range n, a j m := by
  induction n with
  | zero => intro m _; simp [run]
  | succ n ih =>
    intro m hm
    rw [run, Lock.act_other _ (fun h => (H.lock n).ne (by
        have := H.apart m; rw [h] at this; exact absurd (this.symm.trans H.moves) zero_ne_one)) (fun h => (Nat.lt_of_succ_le hm).ne' (H.fresh h)),
      hK n m (Nat.le_of_succ_le hm), ih m (Nat.le_of_succ_le hm), Finset.sum_range_succ, add_assoc]

/-- **THEOREM** (locked throughout). After each lock the relation has the phase of the mode just used, with its own phase shifts. The perturbations
do not enter. -/
theorem held_through (hK : H.Spares K a) (θ : State) (n : ℕ) :
    relPhase (H.run K (n + 1) θ) H.k = θ (H.f n) + ∑ j ∈ Finset.range (n + 1), a j n := by
  rw [run]
  refine ((H.lock n).held _).trans ?_
  change K n _ (H.f n) = _
  rw [hK n n le_rfl, H.run_fresh hK θ n n le_rfl, Finset.sum_range_succ, add_assoc]

end Holder

/-- **There is always room.** Beside any finite set of modes there are fresh ones without end. -/
theorem always_room (V : Finset Nat.Primes) : ∃ f : ℕ → Nat.Primes, Injective f ∧ ∀ n, f n ∉ V := by
  have : Infinite ↥(V : Set Nat.Primes)ᶜ := V.finite_toSet.infinite_compl.to_subtype
  let g := Infinite.natEmbedding ↥(V : Set Nat.Primes)ᶜ
  exact ⟨fun n => g n, Subtype.val_injective.comp g.injective, fun n h => (g n).2 h⟩

/-! ## A program, and its dimension -/

/-- A stack of locks, the last one first. -/
abbrev Program := List Lock

/-- The program as a change of the whole. -/
def run : Program → State → State
  | [], θ => θ
  | L :: P, θ => L.act (run P θ)

/-- To release the last lock is to do it again. -/
theorem release (L : Lock) (P : Program) (θ : State) : L.act (run (L :: P) θ) = run P θ := L.act_act _

/-- Each lock moves a mode, and is made with a mode, that no relation locked so far has, and that no lock so far has moved or used. -/
def Good : Program → Prop
  | [] => True
  | L :: P => (∀ M ∈ P, M.k L.q = 0 ∧ M.k L.r = 0 ∧ M.q ≠ L.r ∧ M.r ≠ L.r) ∧ Good P

theorem run_other {P : Program} {s : Nat.Primes} (h : ∀ M ∈ P, M.q ≠ s ∧ M.r ≠ s) (θ : State) : run P θ s = θ s := by
  induction P with
  | nil => rfl
  | cons L P ih =>
    have hL := h L (by simp)
    rw [run, L.act_other hL.1.symm hL.2.symm, ih fun M hM => h M (by simp [hM])]

/-- **THEOREM** (all locked). Every relation of the program has the phase that its own fresh mode had at the start. -/
theorem all_held {P : Program} (hP : Good P) (θ : State) : ∀ L ∈ P, relPhase (run P θ) L.k = θ L.r := by
  induction P with
  | nil => simp
  | cons L P ih =>
    intro M hM
    rcases List.mem_cons.1 hM with rfl | hM
    · rw [run, Lock.held, run_other fun N hN => ⟨(hP.1 N hN).2.2.1, (hP.1 N hN).2.2.2⟩]
    · rw [run, L.undisturbed (hP.1 M hM).1 (hP.1 M hM).2.1, ih hP.2 M hM]

/-- The relations that the program locks, and all that follow from them. -/
def heldBy (P : Program) : Submodule ℤ Relation := Submodule.span ℤ (Set.range fun i : Fin P.length => (P.get i).k)

/-- **The dimension** of a program on the modes `V`: the number of modes in play, less that of the independent relations locked. -/
def dimension (V : Finset Nat.Primes) (P : Program) : ℕ := V.card - Module.finrank ℤ (heldBy P)

theorem independent {P : Program} (hP : Good P) : LinearIndependent ℤ fun i : Fin P.length => (P.get i).k := by
  induction P with
  | nil => exact Fintype.linearIndependent_iff.2 fun _ _ i => i.elim0
  | cons L P ih =>
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hs : g 0 • L.k + ∑ i : Fin P.length, g i.succ • (P.get i).k = 0 := by
      exact (Fin.sum_univ_succ (n := P.length) fun i => g i • ((L :: P).get i).k).symm.trans hg
    have h0 : g 0 = 0 := by
      have := DFunLike.congr_fun hs L.q
      simp only [Finsupp.add_apply, Finsupp.smul_apply, L.moves, Finsupp.finsetSum_apply, Finsupp.zero_apply] at this
      rw [Finset.sum_eq_zero fun i _ => by rw [(hP.1 _ (List.get_mem P i)).1, smul_zero]] at this
      simpa using this
    rw [h0, zero_smul, zero_add] at hs
    have := Fintype.linearIndependent_iff.1 (ih hP.2) _ hs
    intro i
    exact Fin.cases h0 this i

/-- **THEOREM.** Each lock takes one from the dimension, and each release gives one back. -/
theorem dimension_eq (V : Finset Nat.Primes) {P : Program} (hP : Good P) : dimension V P = V.card - P.length := by
  rw [dimension, heldBy, finrank_span_eq_card (independent hP), Fintype.card_fin]

/-- **THEOREM** (any dimension). For any `n ≤ N` there are `N + 1` modes and a program on them that locks `n` relations, each between two of them,
with its fresh modes outside them. So its dimension is `N + 1 - n`. -/
theorem any_dimension {n N : ℕ} (h : n ≤ N) : ∃ (V : Finset Nat.Primes) (P : Program), V.card = N + 1 ∧ Good P ∧ P.length = n ∧
    (∀ L ∈ P, L.k.support ⊆ V ∧ L.k.support.card = 2 ∧ L.r ∉ V) ∧ dimension V P = N + 1 - n := by
  obtain ⟨e, he, -⟩ := always_room ∅
  let V := (Finset.range (N + 1)).image fun i => e (2 * i)
  have he2 : Injective fun i => e (2 * i) := fun a b h => by have := he h; omega
  have hV : V.card = N + 1 := by rw [Finset.card_image_of_injective _ he2, Finset.card_range]
  have ne : ∀ i j, i ≠ j → e i ≠ e j := fun i j h => he.ne h
  let lk : ℕ → Lock := fun i => ⟨single (e (2 * (i + 1))) 1 - single (e 0) 1, e (2 * (i + 1)), e (2 * i + 1),
    by simp [ne 0 (2 * (i + 1)) (by omega)], by simp [ne (2 * (i + 1)) (2 * i + 1) (by omega), ne 0 (2 * i + 1) (by omega)]⟩
  have pile : ∀ n, ∃ P : Program, Good P ∧ P.length = n ∧ ∀ M ∈ P, ∃ i < n, M = lk i := fun n => by
    induction n with
    | zero => exact ⟨[], trivial, rfl, by simp⟩
    | succ n ih =>
      obtain ⟨P, hP, hl, hm⟩ := ih
      refine ⟨lk n :: P, ⟨fun M hM => ?_, hP⟩, by simp [hl], fun M hM => ?_⟩
      · obtain ⟨i, hi, rfl⟩ := hm M hM
        refine ⟨?_, ?_, ne _ _ (by omega), ne _ _ (by omega)⟩
        · simp [lk, ne (2 * (i + 1)) (2 * (n + 1)) (by omega), ne 0 (2 * (n + 1)) (by omega)]
        · simp [lk, ne (2 * (i + 1)) (2 * n + 1) (by omega), ne 0 (2 * n + 1) (by omega)]
      · rcases List.mem_cons.1 hM with rfl | hM
        · exact ⟨n, n.lt_succ_self, rfl⟩
        · obtain ⟨i, hi, e⟩ := hm M hM; exact ⟨i, by omega, e⟩
  obtain ⟨P, hP, hl, hm⟩ := pile n
  refine ⟨V, P, hV, hP, hl, fun M hM => ?_, by rw [dimension_eq V hP, hV, hl]⟩
  obtain ⟨i, hi, rfl⟩ := hm M hM
  have h0 : e (2 * (i + 1)) ≠ e 0 := ne _ _ (by omega)
  have sup : (lk i).k.support = {e (2 * (i + 1)), e 0} := by
    ext p
    simp only [lk, mem_support_iff, Finsupp.sub_apply, single_apply, Finset.mem_insert, Finset.mem_singleton]
    by_cases h1 : e (2 * (i + 1)) = p
    · subst h1; simp [h0.symm]
    · by_cases h2 : e 0 = p
      · subst h2; simp [h0]
      · simp [h1, h2, Ne.symm h1, Ne.symm h2]
  refine ⟨?_, by rw [sup, Finset.card_pair h0], fun h => ?_⟩
  · rw [sup]
    intro p hp
    rcases Finset.mem_insert.1 hp with rfl | hp
    · exact Finset.mem_image.2 ⟨i + 1, by simp; omega, rfl⟩
    · rw [Finset.mem_singleton.1 hp]; exact Finset.mem_image.2 ⟨0, by simp, rfl⟩
  · obtain ⟨j, -, hj⟩ := Finset.mem_image.1 h
    exact ne (2 * j) (2 * i + 1) (by omega) hj

/-! ## Relations that want different things

A protein's folds are readings of one whole, with a wanted value each. So are the relations here, and these three theorems are about both. -/

/-- **THEOREM** (what can be had together). Relations, as many as we like, can all have their wanted values at once exactly when the values respect every
dependence among the relations. -/
theorem can_all_hold {ι : Type*} (k : ι → Relation) (c : ι → ModePhase) :
    (∃ θ : State, ∀ i, relPhase θ (k i) = c i) ↔ ∀ z : ι →₀ ℤ, linearCombination ℤ k z = 0 → linearCombination ℤ c z = 0 := by
  constructor
  · rintro ⟨θ, h⟩ z hz
    have : linearCombination ℤ c z = relPhase θ (linearCombination ℤ k z) := by simp [linearCombination_apply, Finsupp.sum, h]
    rw [this, hz, map_zero]
  · intro h
    let K := linearCombination ℤ k
    let g : LinearMap.range K →ₗ[ℤ] ModePhase :=
      (LinearMap.ker K).liftQ (linearCombination ℤ c) (fun z hz => LinearMap.mem_ker.2 (h z (LinearMap.mem_ker.1 hz))) ∘ₗ K.quotKerEquivRange.symm.toLinearMap
    have hb : Module.Baer ℤ ModePhase := Module.Baer.of_divisible ModePhase
    obtain ⟨φ, hφ⟩ := hb.extension_property _ (LinearMap.range K).injective_subtype g
    refine ⟨fun p => φ (single p 1), fun i => ?_⟩
    have e : relPhase (fun p => φ (single p 1)) = φ := Finsupp.lhom_ext' fun p => LinearMap.ext_ring (by simp)
    have hi : K (single i 1) = k i := by simp [K]
    have := LinearMap.congr_fun hφ ⟨k i, single i 1, hi⟩
    have hq : K.quotKerEquivRange.symm ⟨k i, single i 1, hi⟩ = Submodule.Quotient.mk (single i 1) := by
      rw [LinearEquiv.symm_apply_eq]; exact Subtype.ext hi.symm
    rw [e]
    simpa [g, hq] using this

/-- **THEOREM** (let go, or go up). `f i` are readings of one whole, of a protein or of the prime modes. Let those in `S` lean on a new mode each. Then
all can be as wanted exactly when all but those in `S` could be before. So the fewest that need a new mode are the fewest that have to be given up. -/
theorem let_go_or_go_up {ι W K : Type*} [AddCommGroup W] [AddCommGroup K] (f : ι → W →+ K) (c : ι → K) (S : Set ι) [DecidablePred (· ∈ S)] :
    (∃ (w : W) (y : ι → K), ∀ i, f i w + (if i ∈ S then y i else 0) = c i) ↔ ∃ w, ∀ i ∉ S, f i w = c i := by
  constructor
  · rintro ⟨w, y, h⟩
    exact ⟨w, fun i hi => by simpa [hi] using h i⟩
  · rintro ⟨w, h⟩
    refine ⟨w, fun i => c i - f i w, fun i => ?_⟩
    by_cases hi : i ∈ S
    · simp [hi]
    · simp [hi, h i hi]

/-- **THEOREM** (never stuck, with room). The prime whole has such modes without end (`always_room`). Give each relation one of its own, and every pattern of
values can be had, whatever the relations and however they depend on each other. -/
theorem never_stuck {ι : Type*} (k : ι → Relation) (c : ι → ModePhase) {r : ι → Nat.Primes} (hr : Injective r) (fresh : ∀ i j, k i (r j) = 0) :
    ∃ θ : State, ∀ i, relPhase θ (k i + single (r i) 1) = c i := by
  refine (can_all_hold _ c).2 fun z hz => ?_
  have : z = 0 := Finsupp.ext fun j => by
    have h := DFunLike.congr_fun hz (r j)
    by_contra hj
    refine hj ?_
    simp only [linearCombination_apply, Finsupp.sum, Finsupp.coe_zero, Pi.zero_apply] at h
    rw [Finsupp.finsetSum_apply, Finset.sum_eq_single_of_mem j (Finsupp.mem_support_iff.2 hj) fun x _ hx => by simp [fresh, hr.ne hx]] at h
    simpa [fresh] using h
  rw [this, map_zero]

/-- **THEOREM** (never more than half a turn away). Any pattern of values that can be had is reached from any state by one move, in which all the modes
turn together and none by more than half a turn. That is so however many relations there are, and so however many patterns. -/
theorem half_a_turn {ι : Type*} {k : ι → Relation} {c : ι → ModePhase} (h : ∃ φ : State, ∀ i, relPhase φ (k i) = c i) (θ : State) :
    ∃ v : Nat.Primes → ℝ, (∀ p, |v p| ≤ Real.pi) ∧ ∀ i, relPhase (θ + fun p => (v p : ModePhase)) (k i) = c i := by
  obtain ⟨φ, h⟩ := h
  have hv : ∀ p, ∃ x : ℝ, |x| ≤ Real.pi ∧ (x : ModePhase) = φ p - θ p := fun p => by
    obtain ⟨x, hx, e⟩ : φ p - θ p ∈ ((↑) : ℝ → ModePhase) '' Set.Ico (-Real.pi) (-Real.pi + 2 * Real.pi) := by
      have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
      rw [AddCircle.coe_image_Ico_eq]; trivial
    exact ⟨x, abs_le.2 ⟨hx.1, by linarith [hx.2]⟩, e⟩
  choose v hb he using hv
  refine ⟨v, hb, fun i => ?_⟩
  rw [show (θ + fun p => (v p : ModePhase)) = φ from funext fun p => by simp [he], h]

/-- **THEOREM** (the whole turns itself the right way). Take any relations, and values that they can have together. From any state, the whole's own
evolution brings them as near those values as we like, and does so again after any `t`. Nothing has to steer it: the one move of `half_a_turn` is made
by the evolution that is there anyway. -/
theorem flow_turns {ι : Type*} (k : ι → Relation) (c : ι → ModePhase) (θ : State)
    (h : ∃ φ : State, ∀ i, relPhase φ (k i) = c i) {U : Set (ι → ModePhase)} (hU : U ∈ nhds c) (a : ℝ) :
    ∃ t ≥ a, (fun i => relPhase (θ + flow t) (k i)) ∈ U := by
  obtain ⟨φ, hφ⟩ := h
  have hc : Continuous fun ψ : State => fun i => relPhase (θ + ψ) (k i) :=
    continuous_pi fun i => (continuous_relPhase (k i)).comp (continuous_const.add continuous_id)
  have hφ' : (fun i => relPhase (θ + (φ - θ)) (k i)) = c := funext fun i => by
    rw [add_sub_cancel]; exact hφ i
  have hpre : (fun ψ : State => fun i => relPhase (θ + ψ) (k i)) ⁻¹' U ∈ nhds (φ - θ) :=
    hc.continuousAt.preimage_mem_nhds (by show U ∈ nhds (fun i => relPhase (θ + (φ - θ)) (k i)); rw [hφ']; exact hU)
  obtain ⟨y, hyU, t, ht, rfl⟩ := mem_closure_iff_nhds.1 (dense_flow_tail a (φ - θ)) _ hpre
  exact ⟨t, ht, hyU⟩

/-- **THEOREM** (to any tolerance). The same for finitely many relations at once, in phase. -/
theorem flow_turns_near {ι : Type*} [Fintype ι] (k : ι → Relation) (c : ι → ModePhase) (θ : State)
    (h : ∃ φ : State, ∀ i, relPhase φ (k i) = c i) {ε : ℝ} (hε : 0 < ε) (a : ℝ) :
    ∃ t ≥ a, ∀ i, dist (relPhase (θ + flow t) (k i)) (c i) < ε := by
  obtain ⟨t, ht, hm⟩ := flow_turns k c θ h (Metric.ball_mem_nhds c hε) a
  exact ⟨t, ht, fun i => (dist_pi_lt_iff hε).1 (Metric.mem_ball.1 hm) i⟩

/-- **THEOREM** (what it costs to bring out one pattern). Read `d` modes to `L X` windows each and
there are `∏ L X` patterns. The whole's own evolution passes through every one of them after any
time (`Whole.visits_after`), and writes nothing on the way. Holding `k` relations costs `k` modes
(`dimension_eq`), whatever that count is. So what a whole pays to bring out one pattern goes as the
logarithm of the number it passes through, and the patterns are had by not reading them. -/
theorem patterns_card {d : ℕ} (L : Fin d → ℕ) [∀ X, NeZero (L X)] :
    Fintype.card (Phase L) = ∏ X, L X := by
  simp [Phase, ZMod.card]

/-! ## Which programs last -/

theorem frequency_eq (k : Relation) : frequency k = linearCombination ℤ (fun p : Nat.Primes => Real.log (p.val : ℝ)) k := by
  simp [frequency, linearCombination_apply, zsmul_eq_mul]

/-- Under the whole's own evolution a relation drifts at a constant frequency. By `frequency_ne_zero` it is never zero. -/
theorem relPhase_flow (t : ℝ) (k : Relation) : relPhase (flow t) k = ((t * frequency k : ℝ) : ModePhase) := by
  rw [relPhase_eq, frequency, Finsupp.sum, Finset.mul_sum]
  refine (Finset.sum_congr rfl fun p _ => ?_).trans (map_sum (QuotientAddGroup.mk' (AddSubgroup.zmultiples (2 * Real.pi))) _ _).symm
  change k p • ((t * Real.log p : ℝ) : ModePhase) = ((t * (k p * Real.log p) : ℝ) : ModePhase)
  rw [← AddCircle.coe_zsmul, zsmul_eq_mul]; congr 1; ring

/-- After one lock the relation has only the drift of the evolution. -/
theorem Lock.drifts (L : Lock) (t : ℝ) (θ : State) : relPhase (flow t + L.act θ) L.k - θ L.r = ((t * frequency L.k : ℝ) : ModePhase) := by
  rw [relPhase_add, L.held, relPhase_flow, add_sub_cancel_right]

/-- **THEOREM** (how long one lock lasts). The relation stays within `w` of where it was put for `w` over its frequency. -/
theorem Lock.lasts (L : Lock) {T w : ℝ} (h : T * |frequency L.k| ≤ w) {t : ℝ} (ht : |t| ≤ T) (θ : State) :
    ‖relPhase (flow t + L.act θ) L.k - θ L.r‖ ≤ w := by
  rw [L.drifts]
  refine (QuotientAddGroup.norm_mk_le_norm (S := AddSubgroup.zmultiples (2 * Real.pi)) (m := t * frequency L.k)).trans (le_trans ?_ h)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_right ht (abs_nonneg _)

/-- **THEOREM** (none lasts for good). At arbitrarily large `t` the relation is as far off as it can be. -/
theorem Lock.not_for_good (L : Lock) (a : ℝ) (θ : State) : ∃ t > a, ‖relPhase (flow t + L.act θ) L.k - θ L.r‖ = Real.pi := by
  have hf : frequency L.k ≠ 0 := frequency_ne_zero fun h => by have := L.moves; rw [h] at this; simp at this
  have half : ∀ m : ℤ, ‖((Real.pi + m * (2 * Real.pi) : ℝ) : ModePhase)‖ = Real.pi := fun m => by
    have h1 : ((Real.pi + m * (2 * Real.pi) : ℝ) : ModePhase) = ((2 * Real.pi / 2 : ℝ) : ModePhase) := by
      rw [AddCircle.coe_add, show ((m * (2 * Real.pi) : ℝ) : ModePhase) = 0 from
        (AddCircle.coe_eq_zero_iff _).2 ⟨m, by rw [zsmul_eq_mul]⟩, add_zero]; congr 1; ring
    rw [h1, AddCircle.norm_half_period_eq, abs_of_pos Real.two_pi_pos]; ring
  have pick : ∃ m : ℤ, a < (Real.pi + m * (2 * Real.pi)) / frequency L.k := by
    have h2 := Real.two_pi_pos
    rcases hf.lt_or_gt with hn | hp
    · obtain ⟨m, hm⟩ := exists_int_lt ((a * frequency L.k - Real.pi) / (2 * Real.pi))
      refine ⟨m, ?_⟩
      rw [lt_div_iff₀ h2] at hm; rw [lt_div_iff_of_neg hn]; linarith
    · obtain ⟨m, hm⟩ := exists_int_gt ((a * frequency L.k - Real.pi) / (2 * Real.pi))
      refine ⟨m, ?_⟩
      rw [div_lt_iff₀ h2] at hm; rw [lt_div_iff₀ hp]; linarith
  obtain ⟨m, hm⟩ := pick
  exact ⟨_, hm, by rw [L.drifts, div_mul_cancel₀ _ hf, half]⟩

/-- The modes of `A` against the modes of `B`, each once. -/
def against (A B : Finset Nat.Primes) : Relation := ∑ p ∈ A, single p 1 - ∑ p ∈ B, single p 1

theorem against_apply (A B : Finset Nat.Primes) (q : Nat.Primes) :
    against A B q = (if q ∈ A then 1 else 0) - (if q ∈ B then 1 else 0) := by
  simp [against, single_apply]

theorem frequency_against (A B : Finset Nat.Primes) :
    frequency (against A B) = ∑ p ∈ A, Real.log (p.val : ℝ) - ∑ p ∈ B, Real.log (p.val : ℝ) := by
  simp [frequency_eq, against, linearCombination_single]

/-- The sum of the frequencies of the modes `V`. -/
def totalFrequency (V : Finset Nat.Primes) : ℝ := ∑ p ∈ V, Real.log (p.val : ℝ)

/-- **THEOREM** (detunings cancel). Take any `n` numbers. Some of them, less some others, come to no more than all of them together over `2 ^ n -
1`. -/
theorem detunings_cancel {ι : Type*} [Fintype ι] [Nonempty ι] (d : ι → ℝ) :
    ∃ I J : Finset ι, I ≠ J ∧ |∑ i ∈ I, d i - ∑ i ∈ J, d i| ≤ (∑ i, |d i|) / (2 ^ Fintype.card ι - 1) := by
  classical
  set S := ∑ i, |d i| with hS
  let M := 2 ^ Fintype.card ι - 1
  have h2 : 2 ≤ 2 ^ Fintype.card ι := by simpa using Nat.pow_le_pow_right two_pos (Fintype.card_pos (α := ι))
  have hM : 0 < M := by simp only [M]; omega
  have hMR : (0 : ℝ) < M := by exact_mod_cast hM
  have cM : (M : ℝ) = 2 ^ Fintype.card ι - 1 := by simp only [M]; rw [Nat.cast_sub (by omega)]; simp
  rw [← cM]
  have S0 : 0 ≤ S := Finset.sum_nonneg fun i _ => abs_nonneg _
  rcases S0.eq_or_lt with h0 | h0
  · have z : ∀ i, d i = 0 := fun i => abs_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => abs_nonneg _).1 h0.symm i (Finset.mem_univ i))
    exact ⟨∅, Finset.univ, Finset.univ_nonempty.ne_empty.symm, by simp [z, ← h0]⟩
  let s : Finset ι → ℝ := fun I => ∑ i ∈ I, d i + ∑ i, max (-d i) 0
  have s0 : ∀ I, 0 ≤ s I := fun I => by
    have a : ∑ i ∈ I, -d i ≤ ∑ i ∈ I, max (-d i) 0 := Finset.sum_le_sum fun i _ => le_max_left _ _
    have b : ∑ i ∈ I, max (-d i) 0 ≤ ∑ i, max (-d i) 0 := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ I) fun i _ _ => le_max_right _ _
    rw [Finset.sum_neg_distrib] at a; simp only [s]; linarith
  have s1 : ∀ I, s I ≤ S := fun I => by
    have a : ∑ i ∈ I, d i ≤ ∑ i ∈ I, max (d i) 0 := Finset.sum_le_sum fun i _ => le_max_left _ _
    have b : ∑ i ∈ I, max (d i) 0 ≤ ∑ i, max (d i) 0 := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ I) fun i _ _ => le_max_right _ _
    have c : ∑ i, max (d i) 0 + ∑ i, max (-d i) 0 = S := by
      rw [← Finset.sum_add_distrib, hS]
      refine Finset.sum_congr rfl fun i _ => ?_
      rcases le_total 0 (d i) with h | h
      · rw [max_eq_left h, max_eq_right (by linarith), abs_of_nonneg h, add_zero]
      · rw [max_eq_right h, max_eq_left (by linarith), abs_of_nonpos h, zero_add]
    simp only [s]; linarith
  let e := S / M
  have he : 0 < e := div_pos h0 hMR
  have eM : e * M = S := div_mul_cancel₀ _ hMR.ne'
  let b : Finset ι → ℕ := fun I => min ⌊s I / e⌋₊ (M - 1)
  obtain ⟨I, _, J, _, hIJ, hb⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to (s := (Finset.univ : Finset (Finset ι))) (t := Finset.range M)
    (f := b)
    (by rw [Finset.card_range, Finset.card_univ, Fintype.card_finset]; simp only [M]; omega)
    (fun I _ => by simp only [b, Finset.coe_range, Set.mem_Iio]; omega)
  have lo : ∀ I, b I * e ≤ s I := fun I => by
    rw [← le_div_iff₀ he]
    exact (Nat.cast_le.2 (min_le_left _ _)).trans (Nat.floor_le (div_nonneg (s0 I) he.le))
  have hi : ∀ I, s I ≤ (b I + 1) * e := fun I => by
    rcases le_total ⌊s I / e⌋₊ (M - 1) with h | h
    · rw [← div_le_iff₀ he]; simp only [b, min_eq_left h]; exact (Nat.lt_floor_add_one _).le
    · simp only [b, min_eq_right h]
      have : ((M - 1 : ℕ) : ℝ) + 1 = M := by exact_mod_cast Nat.sub_add_cancel hM
      rw [this, mul_comm, eM]; exact s1 I
  refine ⟨I, J, hIJ, ?_⟩
  have x1 := lo I; have x2 := hi I; have y1 := lo J; have y2 := hi J
  rw [hb] at x1 x2
  have : ∑ i ∈ I, d i - ∑ i ∈ J, d i = s I - s J := by simp only [s]; ring
  rw [this, abs_le]
  constructor <;> nlinarith

/-- The logarithms of two whole numbers differ by at least one over the larger. -/
theorem log_gap {a b N : ℕ} (ha : 0 < a) (hb : 0 < b) (h : a ≠ b) (aN : a ≤ N) (bN : b ≤ N) : 1 ≤ |Real.log a - Real.log b| * N := by
  wlog hab : a < b generalizing a b
  · rw [abs_sub_comm]; exact this hb ha h.symm bN aN (by omega)
  have a0 : (0 : ℝ) < a := by exact_mod_cast ha
  have b0 : (0 : ℝ) < b := by exact_mod_cast hb
  have h1 := Real.one_sub_inv_le_log_of_pos (div_pos b0 a0)
  rw [Real.log_div b0.ne' a0.ne', inv_div] at h1
  have ab : (a : ℝ) + 1 ≤ b := by exact_mod_cast hab
  have h2 : 1 / (b : ℝ) ≤ 1 - a / b := by rw [one_sub_div b0.ne']; gcongr; linarith
  calc (1 : ℝ) = 1 / b * b := by field_simp
    _ ≤ |Real.log a - Real.log b| * N := by
      gcongr
      rw [abs_sub_comm]; exact (h2.trans h1).trans (le_abs_self _)

/-- **THEOREM** (more dimensions last longer). On any `n` modes there is a lock that takes each of them at most once, and whose frequency is no more
than the sum of theirs over `2 ^ n - 1`. -/
theorem slow_lock {V : Finset Nat.Primes} (hV : V.Nonempty) {r : Nat.Primes} (hr : r ∉ V) :
    ∃ L : Lock, L.r = r ∧ (∃ A ⊆ V, ∃ B ⊆ V, L.k = against A B) ∧ |frequency L.k| ≤ totalFrequency V / (2 ^ V.card - 1) := by
  have := hV.to_subtype
  obtain ⟨I, J, hIJ, h⟩ := detunings_cancel fun p : V => Real.log (p.val.val : ℝ)
  let up : Finset V → Finset Nat.Primes := fun I => I.map (Embedding.subtype _)
  have sub : ∀ I, up I ⊆ V := fun I p hp => by obtain ⟨q, -, rfl⟩ := Finset.mem_map.1 hp; exact q.2
  have tot : ∑ p : V, |Real.log (p.val.val : ℝ)| = totalFrequency V := by
    rw [totalFrequency, ← Finset.sum_coe_sort V]; exact Finset.sum_congr rfl fun p _ => abs_of_pos p.1.2.log_pos
  have key : ∀ I J, |frequency (against (up I) (up J))| ≤ totalFrequency V / (2 ^ V.card - 1) → ¬ up I ⊆ up J →
      ∃ L : Lock, L.r = r ∧ (∃ A ⊆ V, ∃ B ⊆ V, L.k = against A B) ∧ |frequency L.k| ≤ totalFrequency V / (2 ^ V.card - 1) := fun I J h n => by
    obtain ⟨q, qI, qJ⟩ := Finset.not_subset.1 n
    exact ⟨⟨against (up I) (up J), q, r, by simp [against_apply, qI, qJ], by
      rw [against_apply, ite_eq_right fun h => hr (sub I h), ite_eq_right fun h => hr (sub J h), sub_zero]⟩, rfl, ⟨_, sub I, _, sub J, rfl⟩, h⟩
  have close : |frequency (against (up I) (up J))| ≤ totalFrequency V / (2 ^ V.card - 1) := by
    rw [frequency_against, ← tot, ← Fintype.card_coe]; simpa [up] using h
  by_cases n : up I ⊆ up J
  · refine key J I (by rwa [frequency_against, abs_sub_comm, ← frequency_against]) fun n' => hIJ (Finset.map_injective _ (n.antisymm n'))
  · exact key I J close n

/-- **THEOREM** (what it takes). A relation is a ratio of two whole numbers. If neither is more than `N`, it drifts by at least `1 / N`. So to last
long takes a big number: one or two fast modes, or many slow ones. -/
theorem drift_lower_bound {A B : Finset Nat.Primes} {N : ℕ} (hA : ∏ p ∈ A, p.val ≤ N) (hB : ∏ p ∈ B, p.val ≤ N) (h : against A B ≠ 0) :
    1 ≤ |frequency (against A B)| * N := by
  have lg : ∀ A : Finset Nat.Primes, ∑ p ∈ A, Real.log (p.val : ℝ) = Real.log (∏ p ∈ A, p.val : ℕ) := fun A => by
    rw [Nat.cast_prod]; exact (Real.log_prod fun p _ => by exact_mod_cast p.2.ne_zero).symm
  have f := frequency_against A B
  rw [lg, lg] at f
  rw [f]
  exact log_gap (Finset.prod_pos fun p _ => p.2.pos) (Finset.prod_pos fun p _ => p.2.pos)
    (fun e => frequency_ne_zero h (by rw [f, e, sub_self])) hA hB

/-- There are `n` modes with frequency at most `log (2 ^ n)`. -/
theorem low_modes (n : ℕ) : ∃ V : Finset Nat.Primes, V.card = n ∧ ∀ p ∈ V, p.val ≤ 2 ^ n := by
  induction n with
  | zero => exact ⟨∅, rfl, by simp⟩
  | succ n ih =>
    obtain ⟨V, hV, h⟩ := ih
    obtain ⟨p, hp, h1, h2⟩ := Nat.exists_prime_lt_and_le_two_mul (2 ^ n) (by positivity)
    let P : Nat.Primes := ⟨p, hp⟩
    refine ⟨insert P V, ?_, fun q hq => ?_⟩
    · rw [Finset.card_insert_of_notMem fun hm => absurd (h P hm) (not_le.2 h1), hV]
    · rw [pow_succ']
      rcases Finset.mem_insert.1 hq with rfl | hq
      · exact h2
      · exact (h q hq).trans (by omega)

/-- There are relations as slow as we like that take each mode at most once. -/
theorem slow_relation {δ : ℝ} (hδ : 0 < δ) : ∃ L : Lock, (∃ A B, L.k = against A B) ∧ |frequency L.k| ≤ δ := by
  have l2 := Real.log_pos (one_lt_two (α := ℝ))
  have lim : Filter.Tendsto (fun n : ℕ => 2 * Real.log 2 * ((n : ℝ) ^ 2 / 2 ^ n)) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_const_div_const_pow_of_one_lt 2 (one_lt_two (α := ℝ))).const_mul (2 * Real.log 2)
  obtain ⟨n, hn, h1⟩ := ((lim.eventually (gt_mem_nhds hδ)).and (Filter.eventually_ge_atTop 1)).exists
  obtain ⟨V, hV, hp⟩ := low_modes n
  obtain ⟨f, -, hf⟩ := always_room V
  obtain ⟨L, -, ⟨A, -, B, -, hk⟩, hL⟩ := slow_lock (V := V) (Finset.card_pos.1 (by omega)) (hf 0)
  refine ⟨L, ⟨A, B, hk⟩, hL.trans (le_trans ?_ hn.le)⟩
  have pV : totalFrequency V ≤ n * (n * Real.log 2) := by
    calc totalFrequency V ≤ ∑ _p ∈ V, (n * Real.log 2) := Finset.sum_le_sum fun p h => by
          rw [← Real.log_pow]; exact Real.log_le_log (by exact_mod_cast p.2.pos) (by exact_mod_cast hp p h)
      _ = _ := by rw [Finset.sum_const, hV, nsmul_eq_mul]
  have two : (2 : ℝ) ≤ 2 ^ n := by simpa using pow_le_pow_right₀ (one_le_two (α := ℝ)) h1
  rw [hV, ← mul_div_assoc, div_le_div_iff₀ (by linarith) (by positivity)]
  nlinarith [mul_nonneg (mul_nonneg (sq_nonneg (n : ℝ)) l2.le) (sub_nonneg.2 two), mul_le_mul_of_nonneg_right pV (by positivity : (0 : ℝ) ≤ 2 ^ n)]

/-- **THEOREM** (as long as you like). For any length `T` and any window `w` there is a lock that keeps its relation in the window all that while,
and that takes each mode at most once. -/
theorem as_long_as_you_like {w : ℝ} (hw : 0 < w) (T : ℝ) :
    ∃ L : Lock, (∃ A B, L.k = against A B) ∧ ∀ t, |t| ≤ T → ∀ θ, ‖relPhase (flow t + L.act θ) L.k - θ L.r‖ ≤ w := by
  obtain ⟨L, hk, h⟩ := slow_relation (div_pos hw (by positivity : 0 < |T| + 1))
  refine ⟨L, hk, fun t ht θ => L.lasts (T := |T|) ?_ (ht.trans (le_abs_self T)) θ⟩
  rw [le_div_iff₀ (by positivity)] at h
  nlinarith [abs_nonneg (frequency L.k)]

/-- **THEOREM** (what it costs to load them). One quantum in each mode of `V` costs the sum of their
frequencies, which is the logarithm of their product. So the energy to load the modes grows as the
logarithm of the number of patterns they carry (`patterns_card`), times the size of a mode's own
logarithm; it does not grow as that number. -/
theorem load_cost (V : Finset Nat.Primes) :
    totalFrequency V = Real.log (∏ p ∈ V, (p.val : ℝ)) :=
  (Real.log_prod fun p _ => Nat.cast_ne_zero.2 p.2.pos.ne').symm

/-- **THEOREM** (the same exponent as geometry). A whole cut to `R ^ (3/4)` windows across in each of
`d` directions has `R ^ (3 d / 4)` windows in all — modes, not patterns: the patterns in them are that
many times more numerous again. The exponent is the number of directions times the fineness of each:
nothing in it counts steps. -/
theorem windows_pow {R : ℝ} (hR : 0 ≤ R) (d : ℕ) :
    (R ^ ((3 : ℝ) / 4)) ^ d = R ^ ((3 * d : ℝ) / 4) := by
  rw [← Real.rpow_natCast (R ^ ((3 : ℝ) / 4)) d, ← Real.rpow_mul hR]
  ring_nf

/-- **THEOREM** (three directions give 9/4). In three directions that is `R ^ (9/4)` modes: the
degrees of freedom of a flow whose inertial range is `R ^ (3/4)` across in each direction. -/
theorem windows_pow_three {R : ℝ} (hR : 0 ≤ R) :
    (R ^ ((3 : ℝ) / 4)) ^ (3 : ℕ) = R ^ ((9 : ℝ) / 4) := by
  rw [windows_pow hR]; norm_num

/-- **THEOREM** (and what that many modes cost). Loading one quantum into each mode of `V` costs at
least `V.card * log 2`, so the cost is proportional to the number of modes and not to its logarithm.
With `windows_pow_three` the exponent is therefore the same on both sides: `R ^ (9/4)` modes in the
shape of the cut, and `R ^ (9/4)` times `log 2` at least to load them. -/
theorem load_at_least (V : Finset Nat.Primes) : (V.card : ℝ) * Real.log 2 ≤ totalFrequency V := by
  rw [← nsmul_eq_mul]
  exact Finset.card_nsmul_le_sum V _ _ fun p _ =>
    Real.log_le_log two_pos (by exact_mod_cast p.2.two_le)

/-! ## What it costs to keep a lock, in area -/

/-- While a phase with the frequency `f` stays within `w` of one place, it can be carried no further than across the window. -/
theorem stretch {w : ℝ} (hw : w < Real.pi / 2) {f : ℝ} {c : ModePhase} {d : ℝ} (hd : 0 ≤ d)
    (stay : ∀ t, 0 ≤ t → t ≤ d → ‖((t * f : ℝ) : ModePhase) - c‖ ≤ w) : d * |f| ≤ 2 * w := by
  by_contra h
  push Not at h
  have hπ := Real.pi_pos
  have b := stay 0 le_rfl hd
  have h0 : 0 ≤ w := (norm_nonneg _).trans b
  obtain ⟨x, h1, h2⟩ := exists_between (lt_min h (show 2 * w < Real.pi by linarith))
  have hf : 0 < |f| := by
    by_contra h'
    rw [le_antisymm (not_lt.1 h') (abs_nonneg _), mul_zero] at h; linarith
  have a := stay (x / |f|) (div_nonneg (by linarith) hf.le) ((div_le_iff₀ hf).2 (h2.trans_le (min_le_left _ _)).le)
  have big : ‖((x / |f| * f : ℝ) : ModePhase)‖ = x := by
    have hx : |x / |f| * f| = x := by rw [abs_mul, abs_div, abs_abs, div_mul_cancel₀ _ hf.ne', abs_of_nonneg (by linarith)]
    rw [(AddCircle.norm_coe_eq_abs_iff _ Real.two_pi_pos.ne').2, hx]
    rw [hx, abs_of_pos (by positivity)]; linarith [h2.trans_le (min_le_right _ _)]
  have := norm_sub_le (((x / |f| * f : ℝ) : ModePhase) - c) (((0 * f : ℝ) : ModePhase) - c)
  rw [sub_sub_sub_cancel_right, zero_mul, AddCircle.coe_zero, sub_zero, big] at this
  rw [zero_mul, AddCircle.coe_zero] at b
  linarith

/-- **THEOREM** (the price of a lock). Keep a relation in one window through `n` stretches, with any lock before each. All the stretches together
are no longer than `n` crossings of the window. -/
theorem price {w : ℝ} (hw : w < Real.pi / 2) {k : Relation} {c : ModePhase} {n : ℕ} {d : Fin n → ℝ} (hd : ∀ i, 0 ≤ d i) {θ : Fin n → State}
    (stay : ∀ i t, 0 ≤ t → t ≤ d i → ‖relPhase (flow t + θ i) k - c‖ ≤ w) : (∑ i, d i) * |frequency k| ≤ n * (2 * w) := by
  rw [Finset.sum_mul]
  refine (Finset.sum_le_sum fun i _ => stretch hw (c := c - relPhase (θ i) k) (hd i) fun t h0 ht => ?_).trans (by simp)
  have := stay i t h0 ht
  rwa [relPhase_add, relPhase_flow, ← sub_sub_eq_add_sub] at this

/-- **THEOREM** (what a budget allows). Let each fresh mode take `b` of record, and let there be `R` of record to spend. -/
theorem budget {b w T R : ℝ} (hb : 0 < b) (hw0 : 0 ≤ w) (hw : w < Real.pi / 2) {k : Relation} {c : ModePhase} {n : ℕ} (room : n * b ≤ R)
    {d : Fin n → ℝ} (hd : ∀ i, 0 ≤ d i) (hT : ∑ i, d i = T) {θ : Fin n → State}
    (stay : ∀ i t, 0 ≤ t → t ≤ d i → ‖relPhase (flow t + θ i) k - c‖ ≤ w) : T * |frequency k| ≤ 2 * w / b * R := by
  have h := price hw hd stay
  rw [hT] at h
  calc T * |frequency k| ≤ n * (2 * w) := h
    _ = 2 * w / b * (n * b) := by field_simp
    _ ≤ 2 * w / b * R := by gcongr

/-- **THEOREM** (Newton's constant drops out). Let the energy `E` pay for the record at Unruh's temperature, `ħκ / 2π`, and let the area grow by
`A`, with entropy `A / 4Għ`. If no entropy is produced beyond that, the record is set by the energy alone, and Newton's constant is not in it. It
says how much area goes with it. -/
theorem same_record {G ħ κ A E R : ℝ} (hG : 0 < G) (hħ : 0 < ħ) (hκ : 0 < κ) (area : A / (4 * G * ħ) = R) (paid : ħ * κ / (2 * Real.pi) * R = E) :
    R = 2 * Real.pi * E / (ħ * κ) ∧ A = 8 * Real.pi * G / κ * E := by
  have := Real.pi_pos
  subst area
  constructor
  · rw [← paid]; field_simp
  · rw [← paid]; field_simp; ring

/-- **THEOREM** (and what is slow enough does). With half that drift, `n` locks are enough, whichever fresh modes they use. -/
theorem enough {w T : ℝ} {n : ℕ} (hn : 0 < n) (L : Fin n → Lock) {k : Relation} (hk : ∀ i, (L i).k = k) (h : T * |frequency k| ≤ n * w)
    (θ : Fin n → State) (i : Fin n) {t : ℝ} (h0 : 0 ≤ t) (ht : t ≤ T / n) : ‖relPhase (flow t + (L i).act (θ i)) k - θ i (L i).r‖ ≤ w := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have := (L i).lasts (T := T / n) (w := w) (by rw [hk, div_mul_eq_mul_div, div_le_iff₀ hn']; linarith) (by rwa [abs_of_nonneg h0]) (θ i)
  rwa [hk] at this

/-! ## What a lock costs, in energy -/

theorem frequency_add (k m : Relation) : frequency (k + m) = frequency k + frequency m := by simp only [frequency_eq, map_add]

theorem frequency_smul (z : ℤ) (k : Relation) : frequency (z • k) = z * frequency k := by simp only [frequency_eq, map_smul, zsmul_eq_mul]

theorem frequency_single (p : Nat.Primes) : frequency (single p 1) = Real.log (p.val : ℝ) := by simp [frequency_eq]

namespace Lock

variable (L : Lock)

/-- What a lock does to the occupation numbers. `J p` is that of the mode `p`, so the wave is `exp (i relPhase θ J)` and its energy is `frequency
J`. -/
def move (J : Relation) : Relation := J + (J L.r - J L.q) • (L.k - single L.r 1)

/-- **THEOREM.** That is what it does: the wave with its quanta moved, composed with the lock, is the wave before. -/
theorem same_wave (θ : State) (J : Relation) : relPhase (L.act θ) (L.move J) = relPhase θ J := by
  rw [move, map_add, map_smul, map_sub, relPhase_single, one_smul, L.held, L.holds, relPhase_act, off, ← neg_sub (relPhase θ L.k), smul_neg]; abel

/-- The two modes exchange their occupation numbers. The others of the relation take up the difference. -/
theorem move_r (J : Relation) : L.move J L.r = J L.q := by simp [move, L.apart]

theorem move_q (J : Relation) : L.move J L.q = J L.r := by simp [move, L.moves, L.ne]

/-- **THEOREM** (what a lock costs). It is the difference of the two occupation numbers, times the detuning of the relation and the fresh mode. -/
theorem cost (J : Relation) : frequency (L.move J) - frequency J = (J L.r - J L.q) * (frequency L.k - Real.log (L.r.val : ℝ)) := by
  rw [move, sub_eq_add_neg L.k, ← neg_one_smul ℤ (single L.r (1 : ℤ)), frequency_add, frequency_smul, frequency_add, frequency_smul, frequency_single]
  push_cast; ring

/-- **THEOREM** (when a lock is free). Exactly when the mode that is moved and the fresh mode have equal occupation numbers. By unique factorisation
nothing else will do. -/
theorem free_iff (J : Relation) : frequency (L.move J) = frequency J ↔ J L.r = J L.q := by
  have h : frequency L.k - Real.log (L.r.val : ℝ) ≠ 0 := by
    have e : frequency (L.k - single L.r 1) = frequency L.k - Real.log (L.r.val : ℝ) := by
      rw [sub_eq_add_neg, ← neg_one_smul ℤ (single L.r (1 : ℤ)), frequency_add, frequency_smul, frequency_single]; push_cast; ring
    rw [← e]
    refine frequency_ne_zero fun h => ?_
    have := DFunLike.congr_fun h L.r
    simp [L.apart] at this
  rw [← sub_eq_zero, L.cost, mul_eq_zero, or_iff_left h, sub_eq_zero, Int.cast_inj]

/-- **THEOREM** (an empty fresh mode). It takes over the quanta of the mode that is moved, and has to be paid for them at its own frequency, less
that of the relation. -/
theorem cost_empty {J : Relation} (h : J L.r = 0) :
    frequency (L.move J) - frequency J = J L.q * (Real.log (L.r.val : ℝ) - frequency L.k) := by rw [L.cost, h]; push_cast; ring

/-- **THEOREM** (equal occupation). If the fresh mode has as many quanta as the mode that is moved, no quanta move at all. The lock is free, and it
is possible. -/
theorem equal_occupation {J : Relation} (h : J L.r = J L.q) : L.move J = J := by rw [move, h, sub_self, zero_smul, add_zero]

theorem move_other (J : Relation) {s : Nat.Primes} (hr : s ≠ L.r) : L.move J s = J s + (J L.r - J L.q) * L.k s := by
  simp [move, Finsupp.single_eq_of_ne hr]

/-- No occupation number is negative. -/
def Forward (J : Relation) : Prop := ∀ p, 0 ≤ J p

/-- **THEOREM** (only swaps are always possible). A lock that never needs a negative occupation number, whatever the wave, exchanges two single
modes and no more. -/
theorem always_possible_iff_swap : (∀ J, Forward J → Forward (L.move J)) ↔ L.k = single L.q 1 := by
  have one : ∀ p, Forward (single p 1) := fun p s => by rw [single_apply]; split_ifs <;> simp
  constructor
  · intro h
    ext s
    by_cases hq : s = L.q
    · rw [hq, L.moves, single_eq_same]
    by_cases hr : s = L.r
    · rw [hr, L.apart, Finsupp.single_eq_of_ne L.ne.symm]
    have a := h _ (one L.q) s
    have b := h _ (one L.r) s
    rw [L.move_other _ hr, Finsupp.single_eq_of_ne hq, Finsupp.single_eq_of_ne L.ne.symm, single_eq_same] at a
    rw [L.move_other _ hr, Finsupp.single_eq_of_ne hr, Finsupp.single_eq_of_ne L.ne, single_eq_same] at b
    rw [Finsupp.single_eq_of_ne hq]; omega
  · intro h J hJ s
    by_cases hr : s = L.r
    · rw [hr, L.move_r]; exact hJ _
    by_cases hq : s = L.q
    · rw [hq, L.move_q]; exact hJ _
    rw [L.move_other _ hr, h, Finsupp.single_eq_of_ne hq, mul_zero, add_zero]; exact hJ _

/-- **THEOREM** (with enough quanta any lock is possible). It is enough that each other mode of the relation has as many as the lock can ask of it. -/
theorem possible {J : Relation} (hJ : Forward J) (h : ∀ s, s ≠ L.q → |J L.r - J L.q| * |L.k s| ≤ J s) : Forward (L.move J) := fun s => by
  by_cases hr : s = L.r
  · rw [hr, L.move_r]; exact hJ _
  by_cases hq : s = L.q
  · rw [hq, L.move_q]; exact hJ _
  rw [L.move_other _ hr]
  have := h s hq
  rw [← abs_mul] at this
  linarith [neg_abs_le ((J L.r - J L.q) * L.k s)]

/-- The modes that a lock has to do with. -/
def modes : Finset Nat.Primes := insert L.r L.k.support

theorem q_mem : L.q ∈ L.modes := Finset.mem_insert_of_mem (mem_support_iff.2 (by rw [L.moves]; exact one_ne_zero))

theorem r_mem : L.r ∈ L.modes := Finset.mem_insert_self ..

/-- `N` more quanta in each of them. -/
def lift (N : ℕ) (J : Relation) : Relation := J + (N : ℤ) • against L.modes ∅

theorem lift_apply (N : ℕ) (J : Relation) (s : Nat.Primes) : L.lift N J s = J s + if s ∈ L.modes then (N : ℤ) else 0 := by
  simp [lift, against_apply]

/-- Every wave is multiplied by the same phase. So the modulus of the state is the same everywhere, and nothing that is read off the phases has
changed. -/
theorem relPhase_lift (N : ℕ) (θ : State) (J : Relation) : relPhase θ (L.lift N J) = relPhase θ J + (N : ℤ) • relPhase θ (against L.modes ∅) := by
  rw [lift, map_add, map_smul]

/-- What it takes: `N` quanta of each. -/
theorem frequency_lift (N : ℕ) (J : Relation) : frequency (L.lift N J) = frequency J + N * totalFrequency L.modes := by
  rw [lift, frequency_add, frequency_smul, frequency_against]; simp [totalFrequency]

/-- The lock does the same to a wave with more quanta. -/
theorem move_lift (N : ℕ) (J : Relation) : L.move (L.lift N J) = L.lift N (L.move J) := by
  rw [move, L.lift_apply, L.lift_apply, ite_eq_left L.q_mem, ite_eq_left L.r_mem, add_sub_add_right_eq_sub, lift, lift, move]; abel

/-- **THEOREM** (as nearly possible as we like). Take any state whose waves have no negative occupation numbers, with weights `p`. Put `N` more
quanta in each mode of the lock. The fraction of the state for which the lock is not possible goes to zero as `N` grows. -/
theorem nearly_possible {p : Relation → ℝ} (hp : Summable p) (h0 : ∀ J, 0 ≤ p J) (hJ : ∀ J, p J ≠ 0 → Forward J) :
    Filter.Tendsto (fun N : ℕ => ∑' J, open Classical in if Forward (L.move (L.lift N J)) then 0 else p J) Filter.atTop (nhds 0) := by
  classical
  refine (tendsto_tsum_of_dominated_convergence (g := fun _ => (0 : ℝ)) hp (fun J => ?_) (Filter.Eventually.of_forall fun N J => ?_)).trans_eq (by rw [tsum_zero])
  · by_cases h : p J = 0
    · simp [h]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (|J L.r - J L.q| * ∑ s ∈ L.k.support, |L.k s|).toNat] with N hN
    refine (ite_eq_left ?_).symm
    have hf := hJ J h
    have big : |J L.r - J L.q| * ∑ s ∈ L.k.support, |L.k s| ≤ N := Int.toNat_le.1 hN
    refine L.possible (fun s => ?_) fun s _ => ?_
    · rw [L.lift_apply]; have := hf s; split_ifs <;> omega
    · rw [L.lift_apply, L.lift_apply, L.lift_apply, ite_eq_left L.q_mem, ite_eq_left L.r_mem,
        add_sub_add_right_eq_sub]
      by_cases hs : s ∈ L.k.support
      · rw [ite_eq_left (show s ∈ L.modes from Finset.mem_insert_of_mem hs)]
        have := mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun s => |L.k s|) (fun _ _ => abs_nonneg _) hs) (abs_nonneg (J L.r - J L.q))
        linarith [hf s]
      · rw [notMem_support_iff.1 hs, abs_zero, mul_zero]
        have := hf s; split_ifs <;> omega
  · split_ifs
    · simpa using h0 J
    · rw [Real.norm_of_nonneg (h0 J)]

end Lock

/-! ## A controlled lock -/

/-- A controlled lock: lock only when the other modes satisfy `C`. -/
def controlled (C : Set State) (L : Lock) (θ : State) : State := open Classical in if θ ∈ C then L.act θ else θ

/-- The lock does not touch what controls it. -/
def ControlDisjoint (C : Set State) (L : Lock) : Prop := ∀ θ, L.act θ ∈ C ↔ θ ∈ C

/-- It is still an involution. -/
theorem controlled_controlled {C : Set State} {L : Lock} (h : ControlDisjoint C L) (θ : State) : controlled C L (controlled C L θ) = θ := by
  unfold controlled
  by_cases hθ : θ ∈ C
  · rw [ite_eq_left hθ, ite_eq_left ((h θ).2 hθ), L.act_act]
  · rw [ite_eq_right hθ, ite_eq_right hθ]

/-- A law made of locks that wait. -/
inductive Made : (State → State) → Prop
  | nothing : Made id
  | step {T : State → State} {C : Set State} {L : Lock} (h : ControlDisjoint C L) (hT : Made T) : Made fun θ => controlled C L (T θ)

theorem Made.comp {S T : State → State} (hS : Made S) (hT : Made T) : Made (S ∘ T) := by
  induction hS with
  | nothing => exact hT
  | step h _ ih => exact .step h ih

/-- **Such a law can always be undone.** -/
theorem Made.bijective {T : State → State} (hT : Made T) : Bijective T := by
  induction hT with
  | nothing => exact bijective_id
  | step h _ ih => exact (Involutive.bijective (controlled_controlled h)).comp ih

/-- Exchange two modes. -/
def swap {a b : Nat.Primes} (h : a ≠ b) : Lock := ⟨single a 1, a, b, by simp, by simp [h]⟩

theorem swap_a {a b : Nat.Primes} (h : a ≠ b) (θ : State) : (swap h).act θ a = θ b := by
  refine ((swap h).act_q θ).trans ?_; simp [Lock.off, swap]

/-- **THEOREM** (one law, every Boolean function). Read `n` modes `x` by yes or no (`B`). Let there be a fresh mode for each of the `2 ^ n` answers
they can give. There is one law, made of controlled locks, that brings to a set mode the phase of the fresh mode for the answer given. It touches
the fresh modes only. So the state of the fresh modes says which function is computed, and the law is the same for all. -/
theorem universal_law (B : Set ModePhase) (n : ℕ) : ∀ (x : Fin n → Nat.Primes) (t : (Fin n → Prop) → Nat.Primes), Injective t → (∀ i y, x i ≠ t y) →
    ∃ (T : State → State) (o : Nat.Primes), Made T ∧ o ∈ Set.range t ∧ (∀ θ s, s ∉ Set.range t → T θ s = θ s) ∧
      ∀ θ, T θ o = θ (t fun i => θ (x i) ∈ B) := by
  induction n with
  | zero =>
    intro x t _ _
    exact ⟨id, t default, .nothing, ⟨_, rfl⟩, fun _ _ _ => rfl, fun θ => by rw [id, Subsingleton.elim (fun i => θ (x i) ∈ B) default]⟩
  | succ n ih =>
    intro x t ht hx
    have inj : ∀ v : Prop, Injective fun y : Fin n → Prop => t (Fin.cons v y) := fun v y z h => (Fin.cons_injective2.eq_iff.1 (ht h)).2
    obtain ⟨T, o, mT, ⟨y, ho⟩, kT, eT⟩ := ih (fun i => x i.succ) (fun y => t (Fin.cons True y)) (inj _) fun i y => hx _ _
    obtain ⟨F, u, mF, ⟨z, hu⟩, kF, eF⟩ := ih (fun i => x i.succ) (fun y => t (Fin.cons False y)) (inj _) fun i y => hx _ _
    have apart : ∀ y z : Fin n → Prop, t (Fin.cons True y) ≠ t (Fin.cons False z) := fun y z h => by
      have := (Fin.cons_injective2.eq_iff.1 (ht h)).1; simp at this
    have huo : u ≠ o := by rw [← ho, ← hu]; exact (apart y z).symm
    have hC : ControlDisjoint {θ | θ (x 0) ∈ B} (swap huo) := fun θ => by
      simp only [Set.mem_ofPred_eq]
      rw [Lock.act_other _ (by rw [show (swap huo).q = u from rfl, ← hu]; exact hx _ _) (by rw [show (swap huo).r = o from rfl, ← ho]; exact hx _ _)]
    have kF' : ∀ θ y, F θ (t (Fin.cons True y)) = θ (t (Fin.cons True y)) := fun θ y => kF θ _ (by rintro ⟨w, hw⟩; exact apart y w hw.symm)
    have kT' : ∀ θ y, T θ (t (Fin.cons False y)) = θ (t (Fin.cons False y)) := fun θ y => kT θ _ (by rintro ⟨w, hw⟩; exact apart w y hw)
    have kx : ∀ θ i, F θ (x i) = θ (x i) := fun θ i => kF θ _ (by rintro ⟨w, hw⟩; exact hx _ _ hw.symm)
    have kx' : ∀ θ i, T θ (x i) = θ (x i) := fun θ i => kT θ _ (by rintro ⟨w, hw⟩; exact hx _ _ hw.symm)
    have vo : ∀ θ, T (F θ) o = θ (t (Fin.cons True fun i => θ (x i.succ) ∈ B)) := fun θ => by rw [eT]; simp only [kx, kF']
    have vu : ∀ θ, T (F θ) u = θ (t (Fin.cons False fun i => θ (x i.succ) ∈ B)) := fun θ => by rw [← hu]; exact (kT' _ _).trans ((congrArg (F θ) hu).trans (eF θ))
    refine ⟨fun θ => controlled {θ | θ (x 0) ∈ B} (swap huo) (T (F θ)), u, .step hC (mT.comp mF), ⟨_, hu⟩, fun θ s hs => ?_, fun θ => ?_⟩
    · change controlled _ _ (T (F θ)) s = θ s
      have h1 : T (F θ) s = θ s := by
        rw [kT _ _ (by rintro ⟨w, hw⟩; exact hs ⟨_, hw⟩), kF _ _ (by rintro ⟨w, hw⟩; exact hs ⟨_, hw⟩)]
      unfold controlled
      split_ifs
      · rw [Lock.act_other _ (by rintro rfl; exact hs ⟨_, hu⟩) (by rintro rfl; exact hs ⟨_, ho⟩), h1]
      · exact h1
    · have hm : T (F θ) ∈ {θ : State | θ (x 0) ∈ B} ↔ θ (x 0) ∈ B := by rw [Set.mem_ofPred_eq, kx', kx]
      have hc : (fun i => θ (x i) ∈ B) = Fin.cons (θ (x 0) ∈ B) fun i => θ (x i.succ) ∈ B := by
        funext i; exact Fin.cases rfl (fun _ => rfl) i
      change controlled _ _ (T (F θ)) u = _
      unfold controlled
      by_cases h : θ (x 0) ∈ B
      · rw [ite_eq_left (hm.2 h), swap_a, vo, hc, eq_true h]
      · rw [ite_eq_right (hm.not.2 h), vu, hc, eq_false h]

end

end DimensionalUnification.Hysteresis

#print axioms DimensionalUnification.Hysteresis.no_free_lock
#print axioms DimensionalUnification.Hysteresis.Lock.measurePreserving_act
#print axioms DimensionalUnification.Hysteresis.Lock.hysteresis
#print axioms DimensionalUnification.Hysteresis.Lock.view_cannot_undo
#print axioms DimensionalUnification.Hysteresis.Lock.loop_opens
#print axioms DimensionalUnification.Hysteresis.Holder.held_through
#print axioms DimensionalUnification.Hysteresis.all_held
#print axioms DimensionalUnification.Hysteresis.dimension_eq
#print axioms DimensionalUnification.Hysteresis.any_dimension
#print axioms DimensionalUnification.Hysteresis.universal_law
#print axioms DimensionalUnification.Hysteresis.can_all_hold
#print axioms DimensionalUnification.Hysteresis.let_go_or_go_up
#print axioms DimensionalUnification.Hysteresis.never_stuck
#print axioms DimensionalUnification.Hysteresis.half_a_turn
#print axioms DimensionalUnification.Hysteresis.flow_turns
#print axioms DimensionalUnification.Hysteresis.flow_turns_near
#print axioms DimensionalUnification.Hysteresis.patterns_card
#print axioms DimensionalUnification.Hysteresis.load_cost
#print axioms DimensionalUnification.Hysteresis.windows_pow
#print axioms DimensionalUnification.Hysteresis.windows_pow_three
#print axioms DimensionalUnification.Hysteresis.load_at_least
#print axioms DimensionalUnification.Hysteresis.Made.bijective
#print axioms DimensionalUnification.Hysteresis.Lock.lasts
#print axioms DimensionalUnification.Hysteresis.Lock.not_for_good
#print axioms DimensionalUnification.Hysteresis.slow_lock
#print axioms DimensionalUnification.Hysteresis.drift_lower_bound
#print axioms DimensionalUnification.Hysteresis.as_long_as_you_like
#print axioms DimensionalUnification.Hysteresis.price
#print axioms DimensionalUnification.Hysteresis.budget
#print axioms DimensionalUnification.Hysteresis.same_record
#print axioms DimensionalUnification.Hysteresis.enough
#print axioms DimensionalUnification.Hysteresis.Lock.same_wave
#print axioms DimensionalUnification.Hysteresis.Lock.cost
#print axioms DimensionalUnification.Hysteresis.Lock.free_iff
#print axioms DimensionalUnification.Hysteresis.Lock.always_possible_iff_swap
#print axioms DimensionalUnification.Hysteresis.Lock.possible
#print axioms DimensionalUnification.Hysteresis.Lock.move_lift
#print axioms DimensionalUnification.Hysteresis.Lock.nearly_possible
