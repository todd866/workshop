import DimensionalUnification.Hangs.LineProgram
import DimensionalUnification.Hangs.AutonomousView
import DimensionalUnification.Hangs.NonnegativeEnergy

/-!
# A shift along a line of modes: a view with irreversible dynamics

`AutonomousView` says when a view has autonomous dynamics: exactly when what has left it never comes back. In every case it proves, nothing leaves
the view at all. Here is a change of the whole, one that can be undone, with a view that has autonomous dynamics and does lose norm.

**The change.** A line of prime modes is shifted: each mode of the line takes the phase of the next. The modes off the line may be moved too, but
not by the modes that have passed (`ShiftsLine`). The change is additive, so it preserves the Haar measure (`keeps`). It acts on waves by its
Koopman operator, which is unitary (`koopman`, `evolved`), with the inverse `evolvedBack`.

**The view.** All the waves that do not depend on the modes that have passed (`view`). It holds the mode in view, the modes still to come and every
mode off the line.

For every such change:
* `view_autonomous`: **the view has autonomous dynamics.**
* `evolved_quantum`: one step on, a quantum of a mode of the line is a quantum of the mode one place back. `seen_coming`: so a quantum `k` places
  ahead is seen for `k` steps. `seen_passed`, `lost`: then it has passed, and it is not seen again. `outgoing_ne_bot`: so the outgoing subspace is
  not zero.
* `backwards_invariant`: the view is invariant under the backwards evolution. The change is one and can be undone. The view loses norm one way and
  keeps it the other way.

`AutonomousView.norm_loss_eq_outflow` and `AutonomousView.outflow_orthogonal` hold for this view (by `view_autonomous` and `evolved_add`).

**Two such changes.**
* `lineShift`: the modes off the line are left alone (`shiftsLine_lineShift`). This is the law of `LineProgram` with a body that does not move
  (`lineShift_eq_law`). On one quantum it is the bilateral shift, compressed to a half-line. That is the first example of Sarason's lemma and of the
  scattering theory of Lax and Phillips.
* `recordShift`: first some modes off the line, the record modes, are phase-shifted by the phase of the mode in view, which is how a record is made
  in `Record`. Then the line is shifted (`shiftsLine_recordShift`). This is the law of `LineProgram` with a body that is phase-shifted by the phase
  shown (`recordShift_eq_law`). `recordShift_lost`: a quantum that a record mode held is not seen again. `recordShift_kept_one_step`: one quantum of
  the mode in view together with a record mode is, one step on, one quantum of that record mode. `recordShift_twice`: at the next recording it is
  lost. So record modes that are used at every step keep each record for one step.

A third such change, with a fresh record mode at each step, is in `RecordShift`. There the view keeps a mode and its record mode together, for good.

**How this is meant.** The autonomous dynamics and the loss do not need a record to be made: they are the same with record modes and without. With
`lineShift` no record is made anywhere when a quantum passes. The whole still holds it, in a mode that the view does not depend on, and the step can
be undone. The dynamics of the view is irreversible all the same.

**With a phase shift.** All this holds too when every mode is also phase-shifted by a fixed amount at each step (`view_autonomous_shifted`,
`lost_shifted`).

**What is taken.** Which modes make the line. That the change is additive. That the line is shifted: `EigenstateMaps` shows that for a change that
can be undone and maps energy eigenstates to eigenstates this comes to one thing, that some mode has an infinite orbit. The whole's own evolution
does not shift a line (`AutonomousView.evolution_not_dissipative`). In `recordShift`, that winding numbers may have either sign. The recording step
makes waves with negative winding numbers, which are not in the forward whole of `NonnegativeEnergy`, so it is exact only where those are allowed
(`EigenstateMaps.recordShift_not_both`).

**Not shown.** Why some mode has an infinite orbit. The same for a change that is not additive, such as a body that makes one move or another by
what is shown (`LineProgram.programmable`): there the change has first to be shown to preserve the measure. That space and time are such a view, or
that its dynamics is Einstein's equation.
-/

namespace DimensionalUnification.LineShift

open MeasureTheory Function
open DimensionalUnification.Whole DimensionalUnification.Levels
open DimensionalUnification.WholeMaking (Amp)
open DimensionalUnification.NonnegativeEnergy (lev coef coef_lev memLp_level phaseShift phaseShift_toLp)
open DimensionalUnification.AutonomousView (Autonomous seen outgoing reach)
open scoped InnerProductSpace

noncomputable section

/-! ## The Koopman operator of a change of the whole -/

/-- **The Koopman operator** of a change of the whole that preserves its measure: a wave composed with the change. -/
def koopman (f : State → State) (hf : MeasurePreserving f haar haar) : Amp →ₗᵢ[ℂ] Amp := Lp.compMeasurePreservingₗᵢ ℂ f hf

theorem koopman_koopman {f g : State → State} (hf : MeasurePreserving f haar haar) (hg : MeasurePreserving g haar haar) (ψ : Amp) :
    koopman f hf (koopman g hg ψ) = koopman (g ∘ f) (hg.comp hf) ψ :=
  (Lp.compMeasurePreserving_comp_apply ψ hg hf).symm

theorem koopman_congr {f g : State → State} (h : f = g) (hf : MeasurePreserving f haar haar) (hg : MeasurePreserving g haar haar)
    (ψ : Amp) : koopman f hf ψ = koopman g hg ψ := by
  subst h
  rfl

theorem koopman_toLp {f : State → State} (hf : MeasurePreserving f haar haar) {ψ : State → ℂ} (h : MemLp ψ 2 haar) :
    koopman f hf h.toLp = (h.comp_measurePreserving hf).toLp :=
  Lp.toLp_compMeasurePreserving h hf

/-- The Koopman operator of a power is the power of the Koopman operator. -/
theorem koopman_pow {f : State → State} (hf : MeasurePreserving f haar haar) (n : ℕ) (ψ : Amp) :
    (koopman f hf ^ n) ψ = koopman f^[n] (hf.iterate n) ψ := by
  induction n generalizing ψ with
  | zero =>
    rw [pow_zero]
    exact ((koopman_congr (iterate_zero f) (hf.iterate 0) (MeasurePreserving.id haar) ψ).trans
      (Lp.compMeasurePreserving_id_apply ψ)).symm
  | succ n ih =>
    rw [pow_succ, LinearIsometry.coe_mul, comp_apply, ih, koopman_koopman]
    exact koopman_congr (iterate_succ' f n).symm _ _ ψ

/-- A continuous additive change of the whole preserves its measure. -/
theorem keeps (f : State ≃ₜ+ State) : MeasurePreserving f haar haar := by
  have := ContinuousAddEquiv.isAddHaarMeasure_map haar f
  exact ⟨f.continuous.measurable, Measure.isAddHaarMeasure_eq_of_isProbabilityMeasure (haar.map f) haar⟩

/-- Composed with a change, one quantum of the level `m` is one quantum of the level `n`, when the change takes the one level to the other. -/
theorem koopman_level {f : State → State} (hf : MeasurePreserving f haar haar) {m n : ℕ} (h : ∀ θ, level m (f θ) = level n θ) :
    koopman f hf (lev m) = lev n := by
  show koopman f hf (memLp_level m).toLp = (memLp_level n).toLp
  rw [koopman_toLp]
  exact MemLp.toLp_congr _ _ (.of_forall h)

/-- The level of one quantum of the mode `p`, composed with a change that puts the phase of `q` in the place of `p`, is one quantum of `q`. -/
theorem koopman_lev (f : State ≃ₜ+ State) {p q : Nat.Primes} (h : ∀ θ, f θ p = θ q) : koopman f (keeps f) (lev (p : ℕ)) = lev (q : ℕ) :=
  koopman_level _ fun θ => by rw [Record.level_prime, Record.level_prime, h]

/-! ## Waves that do not depend on some of the modes -/

/-- The waves that do not depend on the modes in `S`: however those modes are phase-shifted, the wave is the same. -/
def apart (S : Set Nat.Primes) : Submodule ℂ Amp where
  carrier := {ψ | ∀ u : State, (∀ p, p ∉ S → u p = 0) → phaseShift u ψ = ψ}
  add_mem' ha hb u hu := by rw [map_add, ha u hu, hb u hu]
  zero_mem' _ _ := map_zero _
  smul_mem' c _ h u hu := by rw [map_smul, h u hu]

theorem isClosed_apart (S : Set Nat.Primes) : IsClosed (apart S : Set Amp) := by
  have h : (apart S : Set Amp) = ⋂ u : {u : State // ∀ p, p ∉ S → u p = 0}, {ψ | phaseShift u.1 ψ = ψ} := by
    ext ψ
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, Subtype.forall]
    rfl
  rw [h]
  exact isClosed_iInter fun u => isClosed_eq (phaseShift u.1).continuous continuous_id

instance (S : Set Nat.Primes) : (apart S).HasOrthogonalProjection := by
  have : CompleteSpace (apart S) := IsClosed.completeSpace_coe (hs := isClosed_apart S)
  infer_instance

/-- Phase-shifting a wave that is composed with a change is composing with it the wave phase-shifted by what the change makes of the shift. -/
theorem phaseShift_koopman (f : State ≃ₜ+ State) (u : State) (ψ : Amp) :
    phaseShift u (koopman f (keeps f) ψ) = koopman f (keeps f) (phaseShift (f u) ψ) := by
  show koopman (u + ·) (measurePreserving_add_left haar u) (koopman f (keeps f) ψ) =
    koopman f (keeps f) (koopman (f u + ·) (measurePreserving_add_left haar (f u)) ψ)
  rw [koopman_koopman, koopman_koopman]
  exact koopman_congr (funext fun θ => map_add f u θ : (f ∘ (u + ·)) = (f u + ·) ∘ f) _ _ ψ

/-- Composed with an additive change, a wave that does not depend on the modes in `S` does not depend on the modes in `S'`, when the change
takes each phase shift of the modes in `S'` to a phase shift of the modes in `S`. -/
theorem koopman_apart (f : State ≃ₜ+ State) {S S' : Set Nat.Primes}
    (h : ∀ u : State, (∀ p, p ∉ S' → u p = 0) → ∀ p, p ∉ S → f u p = 0) {ψ : Amp} (hψ : ψ ∈ apart S) :
    koopman f (keeps f) ψ ∈ apart S' := fun u hu => by rw [phaseShift_koopman, hψ (f u) (h u hu)]

/-- Phase-shifting one quantum of the level `n` multiplies it by the value of the level at the phase shift. -/
theorem phaseShift_lev (u : State) (n : ℕ) : phaseShift u (lev n) = level n u • lev n := by
  rw [lev, phaseShift_toLp, ← MemLp.toLp_const_smul]
  exact MemLp.toLp_congr _ _ (.of_forall fun θ => level_add n u θ)

/-- Phase shifts add. -/
theorem phaseShift_phaseShift (u v : State) (ψ : Amp) : phaseShift u (phaseShift v ψ) = phaseShift (v + u) ψ := by
  show koopman (u + ·) (measurePreserving_add_left haar u) (koopman (v + ·) (measurePreserving_add_left haar v) ψ) =
    koopman ((v + u) + ·) (measurePreserving_add_left haar (v + u)) ψ
  rw [koopman_koopman]
  exact koopman_congr (funext fun θ => (add_assoc v u θ).symm : ((v + ·) ∘ (u + ·) : State → State) = ((v + u) + ·)) _ _ ψ

/-- The zero phase shift changes nothing. -/
theorem phaseShift_zero (ψ : Amp) : phaseShift 0 ψ = ψ := by
  show koopman ((0 : State) + ·) (measurePreserving_add_left haar 0) ψ = ψ
  rw [koopman_congr (funext fun θ => zero_add θ : ((0 : State) + ·) = id) _ (MeasurePreserving.id haar)]
  exact Lp.compMeasurePreserving_id_apply ψ

/-- A phase shift does not change which modes a wave depends on. -/
theorem phaseShift_apart (v : State) {S : Set Nat.Primes} {ψ : Amp} (hψ : ψ ∈ apart S) : phaseShift v ψ ∈ apart S := fun u hu => by
  rw [phaseShift_phaseShift, add_comm v u, ← phaseShift_phaseShift, hψ u hu]

/-- A quantum of one mode does not depend on the other modes. -/
theorem lev_apart {p : Nat.Primes} {S : Set Nat.Primes} (hp : p ∉ S) : lev (p : ℕ) ∈ apart S := fun u hu => by
  rw [phaseShift_lev, Record.level_prime, hu p hp, fourier_eval_zero, one_smul]

/-- A quantum of two modes taken together does not depend on the other modes. -/
theorem lev_mul_apart {p r : Nat.Primes} {S : Set Nat.Primes} (hp : p ∉ S) (hr : r ∉ S) : lev ((p : ℕ) * (r : ℕ)) ∈ apart S :=
  fun u hu => by
  rw [phaseShift_lev, level_mul p.2.ne_zero r.2.ne_zero, Record.level_prime, Record.level_prime, hu p hp, hu r hr, fourier_eval_zero,
    one_mul, one_smul]

/-- A phase shift by `π` of a mode changes the sign of its quantum. -/
theorem half_turn : fourier 1 ((Real.pi : ℝ) : ModePhase) = (-1 : ℂ) := by
  rw [fourier_coe_apply]
  have h : 2 * (Real.pi : ℂ) * Complex.I * ((1 : ℤ) : ℂ) * (Real.pi : ℂ) / ((2 * Real.pi : ℝ) : ℂ) = (Real.pi : ℂ) * Complex.I := by
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
    push_cast
    field_simp
  rw [h, Complex.exp_pi_mul_I]

/-- A phase shift by `-π` is one by `π`. -/
theorem neg_half : -((Real.pi : ℝ) : ModePhase) = ((Real.pi : ℝ) : ModePhase) := by
  refine neg_eq_of_add_eq_zero_left ?_
  rw [← AddCircle.coe_add, ← two_mul]
  exact AddCircle.coe_period _

/-- A wave whose sign is changed by a phase shift of the modes in `S` is orthogonal to a wave that does not depend on them. -/
theorem inner_apart_of_neg {S : Set Nat.Primes} {u : State} (hu : ∀ p, p ∉ S → u p = 0) {ψ : Amp} (h : phaseShift u ψ = -ψ) {x : Amp}
    (hx : x ∈ apart S) : ⟪ψ, x⟫_ℂ = 0 := by
  have h2 := (phaseShift u).inner_map_map ψ x
  rw [h, hx u hu, inner_neg_left] at h2
  linear_combination (-1 / 2 : ℂ) * h2

/-- A quantum of a mode is orthogonal to a wave that does not depend on that mode. -/
theorem inner_lev_apart {p : Nat.Primes} {S : Set Nat.Primes} (hp : p ∈ S) {x : Amp} (hx : x ∈ apart S) :
    ⟪lev (p : ℕ), x⟫_ℂ = 0 := by
  classical
  refine inner_apart_of_neg (u := update 0 p ((Real.pi : ℝ) : ModePhase))
    (fun q hq => update_of_ne (fun h : q = p => hq (h ▸ hp)) _ _) ?_ hx
  rw [phaseShift_lev, Record.level_prime, update_self, half_turn, neg_one_smul]

/-! ## The evolution of the waves -/

/-- **The wave one step on**: the inverse of the Koopman operator. -/
def evolved (f : State ≃ₜ+ State) : Amp →ₗᵢ[ℂ] Amp := koopman f.symm (keeps f.symm)

/-- The wave one step before. -/
def evolvedBack (f : State ≃ₜ+ State) : Amp →ₗᵢ[ℂ] Amp := koopman f (keeps f)

/-- The step can be undone. -/
theorem evolvedBack_evolved (f : State ≃ₜ+ State) (ψ : Amp) : evolvedBack f (evolved f ψ) = ψ := by
  show koopman f (keeps f) (koopman f.symm (keeps f.symm) ψ) = ψ
  rw [koopman_koopman, koopman_congr (funext fun θ => f.symm_apply_apply θ : (f.symm ∘ f) = id) _ (MeasurePreserving.id haar)]
  exact Lp.compMeasurePreserving_id_apply ψ

theorem evolved_add (f : State ≃ₜ+ State) (s t : ℕ) (x : Amp) : (evolved f ^ (s + t)) x = (evolved f ^ s) ((evolved f ^ t) x) := by
  rw [pow_add]
  rfl

/-! ## The line, and the view -/

variable (e : ℤ ↪ Nat.Primes)

/-- Each mode of the line to the next one. The other modes stay. -/
def nextMode : Equiv.Perm Nat.Primes := (Equiv.addRight (1 : ℤ)).viaEmbedding e

theorem nextMode_line (k : ℤ) : nextMode e (e k) = e (k + 1) := by
  rw [nextMode, Equiv.Perm.viaEmbedding_apply, Equiv.coe_addRight]

theorem nextMode_off {p : Nat.Primes} (hp : p ∉ Set.range e) : nextMode e p = p :=
  Equiv.Perm.viaEmbedding_apply_of_notMem _ _ p hp

theorem nextMode_symm_line (k : ℤ) : (nextMode e).symm (e k) = e (k - 1) := by
  rw [Equiv.symm_apply_eq, nextMode_line, sub_add_cancel]

theorem nextMode_symm_off {p : Nat.Primes} (hp : p ∉ Set.range e) : (nextMode e).symm p = p := by
  rw [Equiv.symm_apply_eq, nextMode_off e hp]

/-- **The plain shift**: each mode of the line takes the phase of the next, and the other modes are left alone. -/
def lineShift : State ≃ₜ+ State where
  toFun θ := fun p => θ (nextMode e p)
  invFun θ := fun p => θ ((nextMode e).symm p)
  left_inv θ := funext fun p => congrArg θ ((nextMode e).apply_symm_apply p)
  right_inv θ := funext fun p => congrArg θ ((nextMode e).symm_apply_apply p)
  map_add' _ _ := rfl
  continuous_toFun := continuous_pi fun _ => continuous_apply _
  continuous_invFun := continuous_pi fun _ => continuous_apply _

theorem lineShift_line (θ : State) (k : ℤ) : lineShift e θ (e k) = θ (e (k + 1)) := congrArg θ (nextMode_line e k)

theorem lineShift_off (θ : State) {p : Nat.Primes} (hp : p ∉ Set.range e) : lineShift e θ p = θ p := congrArg θ (nextMode_off e hp)

theorem lineShift_symm_line (θ : State) (k : ℤ) : (lineShift e).symm θ (e k) = θ (e (k - 1)) := congrArg θ (nextMode_symm_line e k)

theorem lineShift_symm_off (θ : State) {p : Nat.Primes} (hp : p ∉ Set.range e) : (lineShift e).symm θ p = θ p :=
  congrArg θ (nextMode_symm_off e hp)

/-- The plain shift is `LineProgram`'s law with a body that does not move. -/
theorem lineShift_eq_law (θ : State) : lineShift e θ = LineProgram.onWhole e (fun _ => Equiv.refl _) (fun _ => 1) θ := by
  funext p
  by_cases hp : p ∈ Set.range e
  · obtain ⟨k, rfl⟩ := hp
    rw [lineShift_line, LineProgram.whole_winds]
  · have h1 : LineProgram.onWhole e (fun _ => Equiv.refl _) (fun _ => 1) θ p =
        (LineProgram.law (1 : ℤ) (fun _ => Equiv.refl (LineProgram.Body e)) (fun _ => 1) (LineProgram.split e θ)).2 ⟨p, hp⟩ := dite_eq_right hp
    rw [h1, lineShift_off e θ hp]
    rfl

/-- One quantum of the mode at place `k` of the line. -/
def quantum (k : ℤ) : Amp := lev ((e k : Nat.Primes) : ℕ)

theorem quantum_ne_zero (k : ℤ) : quantum e k ≠ 0 := fun h => by
  have h1 : coef ((e k : Nat.Primes) : ℕ) (quantum e k) = 1 := by
    rw [quantum, coef_lev (e k).2.ne_zero (e k).2.ne_zero, ite_eq_left rfl]
  rw [h, map_zero] at h1
  exact zero_ne_one h1

/-- The modes of the line that have passed: those that have been in view. -/
def passed : Set Nat.Primes := e '' {k | k < 0}

theorem mem_passed {k : ℤ} (hk : k < 0) : e k ∈ passed e := ⟨k, hk, rfl⟩

theorem not_passed {k : ℤ} (hk : 0 ≤ k) : e k ∉ passed e := fun ⟨j, hj, h⟩ => by
  obtain rfl : j = k := e.injective h
  exact absurd hj (not_lt.2 hk)

theorem off_passed {p : Nat.Primes} (hp : p ∉ Set.range e) : p ∉ passed e := fun ⟨j, _, h⟩ => hp ⟨j, h⟩

/-- **The view**: all the waves that do not depend on the modes that have passed. -/
def view : Submodule ℂ Amp := apart (passed e)

instance : (view e).HasOrthogonalProjection := inferInstanceAs (apart (passed e)).HasOrthogonalProjection

/-- A quantum of the mode in view, or of a mode still to come, is in the view. -/
theorem quantum_view {k : ℤ} (hk : 0 ≤ k) : quantum e k ∈ view e := lev_apart (not_passed e hk)

/-- A quantum of a mode that has passed is orthogonal to the view. -/
theorem quantum_out {k : ℤ} (hk : k < 0) : quantum e k ∈ (view e)ᗮ :=
  (Submodule.mem_orthogonal' (K := view e) _).2 fun _ hx => inner_lev_apart (mem_passed e hk) hx

/-! ## A change that shifts the line -/

/-- **A change that shifts the line.** Each mode of the line takes the phase of the next. The modes off the line may be moved too, by each other
and by what the mode in view shows, but not by the modes that have passed. -/
structure ShiftsLine (f : State ≃ₜ+ State) : Prop where
  /-- Each mode of the line takes the phase of the next. -/
  line : ∀ (θ : State) (k : ℤ), f θ (e k) = θ (e (k + 1))
  /-- A turn of the modes that have passed moves no mode off the line. -/
  rest : ∀ u : State, (∀ p, p ∉ passed e → u p = 0) → ∀ p, p ∉ Set.range e → f u p = 0

variable {e} {f : State ≃ₜ+ State}

theorem ShiftsLine.symm_line (hf : ShiftsLine e f) (θ : State) (k : ℤ) : f.symm θ (e k) = θ (e (k - 1)) := by
  have h := hf.line (f.symm θ) (k - 1)
  rw [f.apply_symm_apply, sub_add_cancel] at h
  exact h.symm

/-- A phase shift of the modes that have passed is still one after the change. -/
theorem ShiftsLine.passed (hf : ShiftsLine e f) {u : State} (hu : ∀ p, p ∉ passed e → u p = 0) : ∀ p, p ∉ passed e → f u p = 0 :=
  fun p hp => by
  by_cases hl : p ∈ Set.range e
  · obtain ⟨k, rfl⟩ := hl
    have hk : 0 ≤ k := not_lt.1 fun h => hp (mem_passed e h)
    rw [hf.line]
    exact hu _ (not_passed e (by omega))
  · exact hf.rest u hu p hl

/-- **The view is invariant under the backwards evolution.** -/
theorem backwards_invariant (hf : ShiftsLine e f) {ψ : Amp} (hψ : ψ ∈ view e) : evolvedBack f ψ ∈ view e :=
  koopman_apart f (fun _ hu => hf.passed hu) hψ

/-- **The view has autonomous dynamics.** -/
theorem view_autonomous (hf : ShiftsLine e f) : Autonomous (fun n : ℕ => evolved f ^ n) (view e) := by
  refine AutonomousView.autonomous_of_backwards_invariant (fun n : ℕ => evolved f ^ n) (view e) (fun x => ?_) (fun s t x => evolved_add f s t x)
    (V := fun n : ℕ => evolvedBack f ^ n) (fun n x => ?_) (fun n x hx => ?_)
  · show (evolved f ^ 0) x = x
    rw [pow_zero]
    rfl
  · show (evolvedBack f ^ n) ((evolved f ^ n) x) = x
    rw [LinearIsometry.coe_pow, LinearIsometry.coe_pow]
    exact LeftInverse.iterate (evolvedBack_evolved f) n x
  · show (evolvedBack f ^ n) x ∈ view e
    rw [LinearIsometry.coe_pow]
    exact Set.MapsTo.iterate (s := (view e : Set Amp)) (fun y hy => backwards_invariant hf hy) n hx

/-- **One step on, a quantum of a mode of the line is a quantum of the mode one place back.** -/
theorem evolved_quantum (hf : ShiftsLine e f) (k : ℤ) : evolved f (quantum e k) = quantum e (k - 1) :=
  koopman_lev f.symm fun θ => hf.symm_line θ k

theorem evolved_pow_quantum (hf : ShiftsLine e f) (n : ℕ) (k : ℤ) : (evolved f ^ n) (quantum e k) = quantum e (k - n) := by
  induction n generalizing k with
  | zero => rw [pow_zero, Nat.cast_zero, sub_zero]; rfl
  | succ n ih =>
    rw [LinearIsometry.coe_pow, iterate_succ_apply, evolved_quantum hf, ← LinearIsometry.coe_pow, ih]
    congr 1
    push_cast
    ring

/-- **A quantum `k` places ahead is seen for `k` steps.** -/
theorem seen_coming (hf : ShiftsLine e f) {k : ℤ} {n : ℕ} (h : (n : ℤ) ≤ k) :
    seen (fun n : ℕ => evolved f ^ n) (view e) n (quantum e k) = quantum e (k - n) := by
  show (view e).starProjection ((evolved f ^ n) (quantum e k)) = _
  rw [evolved_pow_quantum hf]
  exact (Submodule.starProjection_eq_self_iff (K := view e)).2 (quantum_view e (by omega))

/-- **Then it has passed, and it is not seen again.** -/
theorem seen_passed (hf : ShiftsLine e f) {k : ℤ} {n : ℕ} (h : k < n) :
    seen (fun n : ℕ => evolved f ^ n) (view e) n (quantum e k) = 0 := by
  show (view e).starProjection ((evolved f ^ n) (quantum e k)) = 0
  rw [evolved_pow_quantum hf]
  exact (Submodule.starProjection_apply_eq_zero_iff (K := view e)).2 (quantum_out e (by omega))

/-- **A quantum of the mode in view is lost in one step, for good.** -/
theorem lost (hf : ShiftsLine e f) (n : ℕ) : seen (fun n : ℕ => evolved f ^ n) (view e) (n + 1) (quantum e 0) = 0 :=
  seen_passed hf (by push_cast; omega)

/-- **The outgoing subspace is not zero.** -/
theorem outgoing_ne_bot (hf : ShiftsLine e f) : outgoing (fun n : ℕ => evolved f ^ n) (view e) ≠ ⊥ := fun h => by
  have hr : (evolved f ^ 1) (quantum e 0) ∈ reach (fun n : ℕ => evolved f ^ n) (view e) :=
    AutonomousView.mem_reach (fun n : ℕ => evolved f ^ n) (view e) 1 (quantum_view e le_rfl)
  rw [pow_one, evolved_quantum hf] at hr
  have hm : quantum e (0 - 1) ∈ outgoing (fun n : ℕ => evolved f ^ n) (view e) :=
    Submodule.mem_inf.2 ⟨hr, quantum_out e (by norm_num)⟩
  rw [h, Submodule.mem_bot] at hm
  exact quantum_ne_zero e _ hm

/-- **A quantum of a mode is lost in one step, for good, when one step back the mode is phase-shifted back by the mode that has just passed.** -/
theorem lost_of_shifted_back (hf : ShiftsLine e f) {p r : Nat.Primes} (hp : p ∉ passed e) (hr : r ≠ e (-1))
    (hs : ∀ u : State, f.symm u p = -u (e (-1)) + u r) (n : ℕ) :
    seen (fun n : ℕ => evolved f ^ n) (view e) (n + 1) (lev (p : ℕ)) = 0 := by
  classical
  have h1 : seen (fun n : ℕ => evolved f ^ n) (view e) 1 (lev (p : ℕ)) = 0 := by
    show (view e).starProjection ((evolved f ^ 1) (lev (p : ℕ))) = 0
    rw [pow_one]
    refine (Submodule.starProjection_apply_eq_zero_iff (K := view e)).2
      ((Submodule.mem_orthogonal' (K := view e) _).2 fun x hx => ?_)
    refine inner_apart_of_neg (u := update 0 (e (-1)) ((Real.pi : ℝ) : ModePhase))
      (fun p' hp' => update_of_ne (fun h : p' = e (-1) => hp' (h ▸ mem_passed e (show (-1 : ℤ) < 0 by norm_num))) _ _) ?_ hx
    show phaseShift _ (koopman f.symm (keeps f.symm) (lev (p : ℕ))) = -koopman f.symm (keeps f.symm) (lev (p : ℕ))
    rw [phaseShift_koopman, phaseShift_lev, Record.level_prime, hs, update_self, update_of_ne hr, Pi.zero_apply, add_zero, neg_half, half_turn,
      map_smul, neg_one_smul]
  have h := view_autonomous hf n 1 _ (lev_apart hp : lev (p : ℕ) ∈ view e)
  rw [h, h1]
  show (view e).starProjection ((evolved f ^ n) 0) = 0
  rw [map_zero, map_zero]

/-- When a second line, off the first, is shifted as well, the first is still shifted. -/
theorem ShiftsLine.then_lineShift (hf : ShiftsLine e f) (h : ℤ ↪ Nat.Primes) (he : ∀ j k, h j ≠ e k) : ShiftsLine e (f.trans (lineShift h)) where
  line θ k := by
    show lineShift h (f θ) (e k) = θ (e (k + 1))
    rw [lineShift_off h (f θ) (p := e k) (fun ⟨j, hj⟩ => he j k hj), hf.line]
  rest u hu p hp := by
    show lineShift h (f u) p = 0
    by_cases hl : p ∈ Set.range h
    · obtain ⟨j, rfl⟩ := hl
      rw [lineShift_line]
      exact hf.rest u hu _ fun ⟨k, hk⟩ => he (j + 1) k hk.symm
    · rw [lineShift_off h (f u) hl]
      exact hf.rest u hu p hp

/-! ## The same with a phase shift at each step -/

/-- **One step with a phase shift**: the change, and then every mode phase-shifted by a fixed amount. -/
def evolvedShifted (f : State ≃ₜ+ State) (u : State) : Amp →ₗᵢ[ℂ] Amp := (phaseShift u).comp (evolved f)

/-- The same step taken back. -/
def evolvedShiftedBack (f : State ≃ₜ+ State) (u : State) : Amp →ₗᵢ[ℂ] Amp := (evolvedBack f).comp (phaseShift (-u))

theorem evolvedShiftedBack_evolvedShifted (f : State ≃ₜ+ State) (u : State) (ψ : Amp) : evolvedShiftedBack f u (evolvedShifted f u ψ) = ψ := by
  show evolvedBack f (phaseShift (-u) (phaseShift u (evolved f ψ))) = ψ
  rw [phaseShift_phaseShift, add_neg_cancel, phaseShift_zero, evolvedBack_evolved]

theorem evolvedShifted_add (f : State ≃ₜ+ State) (u : State) (s t : ℕ) (x : Amp) :
    (evolvedShifted f u ^ (s + t)) x = (evolvedShifted f u ^ s) ((evolvedShifted f u ^ t) x) := by
  rw [pow_add]
  rfl

/-- With no phase shift it is the step as before. -/
theorem evolvedShifted_zero (f : State ≃ₜ+ State) : evolvedShifted f 0 = evolved f :=
  LinearIsometry.ext fun ψ => phaseShift_zero (evolved f ψ)

/-- The view is still invariant under the backwards evolution. -/
theorem backwards_invariant_shifted (hf : ShiftsLine e f) (u : State) {ψ : Amp} (hψ : ψ ∈ view e) : evolvedShiftedBack f u ψ ∈ view e :=
  backwards_invariant hf (phaseShift_apart (-u) hψ)

/-- **With a phase shift at each step the view still has autonomous dynamics.** -/
theorem view_autonomous_shifted (hf : ShiftsLine e f) (u : State) : Autonomous (fun n : ℕ => evolvedShifted f u ^ n) (view e) := by
  refine AutonomousView.autonomous_of_backwards_invariant (fun n : ℕ => evolvedShifted f u ^ n) (view e) (fun x => ?_) (fun s t x => evolvedShifted_add f u s t x)
    (V := fun n : ℕ => evolvedShiftedBack f u ^ n) (fun n x => ?_) (fun n x hx => ?_)
  · show (evolvedShifted f u ^ 0) x = x
    rw [pow_zero]
    rfl
  · show (evolvedShiftedBack f u ^ n) ((evolvedShifted f u ^ n) x) = x
    rw [LinearIsometry.coe_pow, LinearIsometry.coe_pow]
    exact LeftInverse.iterate (evolvedShiftedBack_evolvedShifted f u) n x
  · show (evolvedShiftedBack f u ^ n) x ∈ view e
    rw [LinearIsometry.coe_pow]
    exact Set.MapsTo.iterate (s := (view e : Set Amp)) (fun y hy => backwards_invariant_shifted hf u hy) n hx

/-- With a phase shift at each step a quantum of a mode of the line is still shifted one place back. Only its phase is changed. -/
theorem evolvedShifted_quantum (hf : ShiftsLine e f) (u : State) (k : ℤ) :
    evolvedShifted f u (quantum e k) = level ((e (k - 1) : Nat.Primes) : ℕ) u • quantum e (k - 1) := by
  show phaseShift u (evolved f (quantum e k)) = _
  rw [evolved_quantum hf, quantum, phaseShift_lev]

theorem evolvedShifted_pow_quantum (hf : ShiftsLine e f) (u : State) (n : ℕ) (k : ℤ) :
    ∃ c : ℂ, (evolvedShifted f u ^ n) (quantum e k) = c • quantum e (k - n) := by
  induction n generalizing k with
  | zero => exact ⟨1, by rw [pow_zero, Nat.cast_zero, sub_zero, one_smul]; rfl⟩
  | succ n ih =>
    obtain ⟨c, hc⟩ := ih (k - 1)
    refine ⟨level ((e (k - 1) : Nat.Primes) : ℕ) u * c, ?_⟩
    have e1 : k - 1 - (n : ℤ) = k - ((n + 1 : ℕ) : ℤ) := by
      push_cast
      ring
    rw [LinearIsometry.coe_pow, iterate_succ_apply, evolvedShifted_quantum hf, ← LinearIsometry.coe_pow, map_smul, hc, smul_smul, e1]

/-- **With a phase shift at each step a quantum of the mode in view is still lost in one step, for good.** -/
theorem lost_shifted (hf : ShiftsLine e f) (u : State) (n : ℕ) :
    seen (fun n : ℕ => evolvedShifted f u ^ n) (view e) (n + 1) (quantum e 0) = 0 := by
  obtain ⟨c, hc⟩ := evolvedShifted_pow_quantum hf u (n + 1) 0
  show (view e).starProjection ((evolvedShifted f u ^ (n + 1)) (quantum e 0)) = 0
  rw [hc]
  exact (Submodule.starProjection_apply_eq_zero_iff (K := view e)).2
    ((view e)ᗮ.smul_mem c (quantum_out e (by push_cast; omega)))

/-- **So it leaves the view.** -/
theorem leaves_shifted (hf : ShiftsLine e f) (u : State) : evolvedShifted f u (quantum e 0) ∉ view e := fun h => by
  have h1 : (view e).starProjection ((evolvedShifted f u ^ (0 + 1)) (quantum e 0)) = 0 := lost_shifted hf u 0
  rw [zero_add, pow_one, (Submodule.starProjection_eq_self_iff (K := view e)).2 h] at h1
  exact quantum_ne_zero e 0 ((evolvedShifted f u).injective (h1.trans (map_zero _).symm))

variable (e)

/-- The plain shift is such a change. -/
theorem shiftsLine_lineShift : ShiftsLine e (lineShift e) :=
  ⟨lineShift_line e, fun u hu p hp => (lineShift_off e u hp).trans (hu p (off_passed e hp))⟩

/-! ## A body that keeps a record -/

variable {d : ℕ} (q : Fin d → Nat.Primes) (hq : ∀ X, q X ∉ Set.range e)

/-- **The mode in view is recorded in the record modes, and then the line is shifted.** Each record mode `q X` is phase-shifted by the phase that the
mode in view shows, which is how a record is made in `Record`. -/
def recordShift : State ≃ₜ+ State :=
  (Record.cwriteEquiv (p := fun _ : Fin d => e 0) (q := q) fun _ Y h => hq Y ⟨0, h⟩).trans (lineShift e)

/-- That is such a change too. -/
theorem shiftsLine_recordShift : ShiftsLine e (recordShift e q hq) where
  line θ k := by
    show lineShift e (Record.cwrite (fun _ => e 0) q θ) (e k) = θ (e (k + 1))
    rw [lineShift_line, Record.cwrite, Pi.add_apply, extend_apply' _ _ _ fun ⟨Y, h⟩ => hq Y ⟨k + 1, h.symm⟩, Pi.zero_apply, zero_add]
  rest u hu p hp := by
    have hz : extend q (fun _ : Fin d => u (e 0)) (0 : State) p = 0 := by
      rw [extend_def]
      split_ifs
      · exact hu _ (not_passed e le_rfl)
      · rfl
    show lineShift e (Record.cwrite (fun _ => e 0) q u) p = 0
    rw [lineShift_off e _ hp]
    show extend q (fun _ : Fin d => u (e 0)) (0 : State) p + u p = 0
    rw [hz, zero_add, hu p (off_passed e hp)]

/-- It is `LineProgram`'s law with a body that is phase-shifted by the phase shown. -/
theorem recordShift_eq_law (θ : State) :
    recordShift e q hq θ = LineProgram.onWhole e (fun c => Equiv.addLeft fun b : {p : Nat.Primes // p ∉ Set.range e} =>
      extend q (fun _ : Fin d => c) (0 : State) b) (fun _ => 1) θ := by
  funext p
  by_cases hp : p ∈ Set.range e
  · obtain ⟨k, rfl⟩ := hp
    rw [(shiftsLine_recordShift e q hq).line, LineProgram.whole_winds]
  · have h1 : LineProgram.onWhole e (fun c => Equiv.addLeft fun b : {p : Nat.Primes // p ∉ Set.range e} =>
          extend q (fun _ : Fin d => c) (0 : State) b) (fun _ => 1) θ p =
        (LineProgram.law (1 : ℤ) (fun c => Equiv.addLeft fun b : {p : Nat.Primes // p ∉ Set.range e} =>
          extend q (fun _ : Fin d => c) (0 : State) b) (fun _ => 1) (LineProgram.split e θ)).2 ⟨p, hp⟩ := dite_eq_right hp
    rw [h1]
    show lineShift e (Record.cwrite (fun _ => e 0) q θ) p = _
    rw [lineShift_off e _ hp]
    rfl

/-- What a phase shift becomes, one step back, at a record mode. -/
theorem recordShift_symm_record (hqi : Injective q) (u : State) (X : Fin d) :
    (recordShift e q hq).symm u (q X) = -u (e (-1)) + u (q X) := by
  show -extend q (fun _ : Fin d => (lineShift e).symm u (e 0)) (0 : State) (q X) + (lineShift e).symm u (q X) = _
  rw [hqi.extend_apply, lineShift_symm_line, lineShift_symm_off e u (hq X), zero_sub]

/-- One step back, a mode off the line that is not a record mode is as it was. -/
theorem recordShift_symm_off (u : State) {p : Nat.Primes} (hp : p ∉ Set.range e) (hpq : p ∉ Set.range q) :
    (recordShift e q hq).symm u p = u p := by
  show -extend q (fun _ : Fin d => (lineShift e).symm u (e 0)) (0 : State) p + (lineShift e).symm u p = _
  rw [extend_apply' _ _ _ hpq, Pi.zero_apply, neg_zero, zero_add, lineShift_symm_off e u hp]

/-- **What a record mode held is not seen again once the mode in view has been recorded in it.** -/
theorem recordShift_lost (hqi : Injective q) (X : Fin d) (n : ℕ) :
    seen (fun n : ℕ => evolved (recordShift e q hq) ^ n) (view e) (n + 1) (lev (q X : ℕ)) = 0 :=
  lost_of_shifted_back (shiftsLine_recordShift e q hq) (off_passed e (hq X)) (fun h => hq X ⟨-1, h.symm⟩)
    (fun u => recordShift_symm_record e q hq hqi u X) n

/-- **One quantum of the mode in view together with a record mode is, one step on, one quantum of that record mode.** -/
theorem recordShift_kept_one_step (hqi : Injective q) (X : Fin d) :
    evolved (recordShift e q hq) (lev ((e 0 : ℕ) * (q X : ℕ))) = lev (q X : ℕ) :=
  koopman_level _ fun θ => by
    have h0 : (recordShift e q hq).symm θ (e 0) = θ (e (-1)) := by rw [(shiftsLine_recordShift e q hq).symm_line, zero_sub]
    rw [level_mul (e 0).2.ne_zero (q X).2.ne_zero, Record.level_prime, Record.level_prime, Record.level_prime, h0,
      recordShift_symm_record e q hq hqi, ← fourier_add_point, add_neg_cancel_left]

/-- **At the next recording it is lost.** A record mode in which a record is made at every step keeps each record for one step. -/
theorem recordShift_twice (hqi : Injective q) (X : Fin d) (n : ℕ) :
    seen (fun n : ℕ => evolved (recordShift e q hq) ^ n) (view e) (n + 2) (lev ((e 0 : ℕ) * (q X : ℕ))) = 0 := by
  have hv : lev ((e 0 : ℕ) * (q X : ℕ)) ∈ view e := lev_mul_apart (not_passed e le_rfl) (off_passed e (hq X))
  have h1 : seen (fun n : ℕ => evolved (recordShift e q hq) ^ n) (view e) 1 (lev ((e 0 : ℕ) * (q X : ℕ))) = lev (q X : ℕ) := by
    show (view e).starProjection ((evolved (recordShift e q hq) ^ 1) (lev ((e 0 : ℕ) * (q X : ℕ)))) = _
    rw [pow_one, recordShift_kept_one_step e q hq hqi]
    exact (Submodule.starProjection_eq_self_iff (K := view e)).2 (lev_apart (off_passed e (hq X)))
  have h := view_autonomous (shiftsLine_recordShift e q hq) (n + 1) 1 _ hv
  rw [show n + 2 = n + 1 + 1 from rfl, h, h1]
  exact recordShift_lost e q hq hqi X n

end

end DimensionalUnification.LineShift

#print axioms DimensionalUnification.LineShift.view_autonomous
#print axioms DimensionalUnification.LineShift.backwards_invariant
#print axioms DimensionalUnification.LineShift.seen_coming
#print axioms DimensionalUnification.LineShift.seen_passed
#print axioms DimensionalUnification.LineShift.lost
#print axioms DimensionalUnification.LineShift.outgoing_ne_bot
#print axioms DimensionalUnification.LineShift.lineShift_eq_law
#print axioms DimensionalUnification.LineShift.shiftsLine_lineShift
#print axioms DimensionalUnification.LineShift.shiftsLine_recordShift
#print axioms DimensionalUnification.LineShift.recordShift_eq_law
#print axioms DimensionalUnification.LineShift.recordShift_lost
#print axioms DimensionalUnification.LineShift.recordShift_kept_one_step
#print axioms DimensionalUnification.LineShift.recordShift_twice
#print axioms DimensionalUnification.LineShift.view_autonomous_shifted
#print axioms DimensionalUnification.LineShift.lost_shifted
#print axioms DimensionalUnification.LineShift.leaves_shifted
