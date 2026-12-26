import DimensionalUnification.Hangs.LineShift

/-!
# What the view keeps: a fresh record mode at each step

`LineShift` gives a view with irreversible dynamics. It loses every quantum of the line when its mode passes, and record modes that are used at
every step keep each record for one step. Here each mode is recorded in a record mode of its own, and the view keeps something for good.

**The change.** A second line of prime modes, the record modes, off the first line. The mode in view is recorded in the record mode in place, by a
controlled phase shift, as in `Record`. Then both lines are shifted: the next mode comes into view, and a fresh record mode comes into place
(`freshRecordShift`). It shifts the first line (`shiftsLine_freshRecordShift`). So all of `LineShift` holds: the view has autonomous dynamics, it
loses norm one way, and the change can be undone. In physics this is a collision model, in which a system meets a fresh ancilla at each step.

* `pair_seen`: **a mode together with its record mode is seen for good.** Take one quantum of a mode still to come together with the record mode
  that will be in place when it comes. At every step the view sees all of it (`norm_pair_seen`, `pair_ne_zero`).
* `evolved_pair`, `evolved_pair_zero`, `pair_in_record`: until its mode is in view it is the same pair, one place nearer at each step. When the mode
  passes it is one quantum of the record mode, and from then on it moves along the line of record modes (`evolved_pow_record`).
* `mode_lost`: a quantum of the mode by itself is lost when the mode passes. `alone_lost`: so is a quantum that the record mode in place held by
  itself.

**How this is meant.** The view loses what the mode held alone, and what a record mode held alone before it was used. It keeps what the two hold
together, and what a record mode holds once it has been used. `LineProgram.kept_inside` keeps what was shown in the modes that have passed, which
the view does not depend on. Here the view has it too, in the record modes, and only as correlated with what they held.

**What is taken.** The two lines, that they are shifted, and that the mode in view is recorded in the record mode in place. The prime modes have two
such lines (`two_lines`). That winding numbers may have either sign: the recording step makes waves with negative winding numbers, which are not in
the forward whole of `NonnegativeEnergy`, so it is exact only where those are allowed (`EigenstateMaps.freshRecordShift_not_both`).

**Not shown.** Why some mode has an infinite orbit (`EigenstateMaps`), or what makes the record. More than one quantum of a pair. That space and
time are such a view.
-/

namespace DimensionalUnification.RecordShift

open MeasureTheory Function
open DimensionalUnification.Whole DimensionalUnification.Levels
open DimensionalUnification.WholeMaking (Amp)
open DimensionalUnification.NonnegativeEnergy (lev coef coef_lev)
open DimensionalUnification.AutonomousView (seen)
open DimensionalUnification.LineShift

noncomputable section

variable (e : ℤ ↪ Nat.Primes)

/-- Each record mode is off the line. -/
theorem record_off {h : ℤ ↪ Nat.Primes} (he : ∀ j k, h j ≠ e k) (j : ℤ) : h j ∉ Set.range e := fun ⟨k, hk⟩ => he j k hk.symm

variable (h : ℤ ↪ Nat.Primes) (he : ∀ j k, h j ≠ e k)

/-- **Each mode is recorded in a fresh record mode.** The mode in view is recorded in the record mode in place. Then both lines are shifted: the
next mode comes into view, and a fresh record mode comes into place. -/
def freshRecordShift : State ≃ₜ+ State := (recordShift e (fun _ : Fin 1 => h 0) fun _ => record_off e he 0).trans (lineShift h)

/-- It shifts the first line. -/
theorem shiftsLine_freshRecordShift : ShiftsLine e (freshRecordShift e h he) := (shiftsLine_recordShift e _ _).then_lineShift h he

theorem freshRecordShift_symm_line (θ : State) (k : ℤ) : (freshRecordShift e h he).symm θ (e k) = θ (e (k - 1)) :=
  (shiftsLine_freshRecordShift e h he).symm_line θ k

/-- One step back, the record mode in place is phase-shifted back by the mode that has just passed. -/
theorem freshRecordShift_symm_place (θ : State) : (freshRecordShift e h he).symm θ (h 0) = -θ (e (-1)) + θ (h (-1)) := by
  show (recordShift e (fun _ : Fin 1 => h 0) (fun _ => record_off e he 0)).symm ((lineShift h).symm θ) (h 0) = _
  refine (recordShift_symm_record e (fun _ : Fin 1 => h 0) (fun _ => record_off e he 0) (injective_of_subsingleton _)
    ((lineShift h).symm θ) 0).trans ?_
  show -(lineShift h).symm θ (e (-1)) + (lineShift h).symm θ (h 0) = _
  rw [lineShift_symm_off h θ (p := e (-1)) (fun ⟨j, hj⟩ => he j (-1) hj), lineShift_symm_line, zero_sub]

/-- One step back, every other mode of the line of record modes takes the phase of the one before it. -/
theorem freshRecordShift_symm_record (θ : State) {k : ℤ} (hk : k ≠ 0) : (freshRecordShift e h he).symm θ (h k) = θ (h (k - 1)) := by
  show (recordShift e (fun _ : Fin 1 => h 0) (fun _ => record_off e he 0)).symm ((lineShift h).symm θ) (h k) = _
  rw [recordShift_symm_off e (fun _ : Fin 1 => h 0) (fun _ => record_off e he 0) ((lineShift h).symm θ) (record_off e he k)
    (fun ⟨_, hx⟩ => hk (h.injective hx).symm), lineShift_symm_line]

/-- One quantum of the mode at place `k` of the line together with the record mode at place `k`. -/
def pair (k : ℤ) : Amp := lev (((e k : Nat.Primes) : ℕ) * ((h k : Nat.Primes) : ℕ))

/-- **One step on, a pair still to come is the pair one place nearer.** -/
theorem evolved_pair {k : ℤ} (hk : k ≠ 0) : evolved (freshRecordShift e h he) (pair e h k) = pair e h (k - 1) := by
  refine koopman_level (m := ((e k : Nat.Primes) : ℕ) * ((h k : Nat.Primes) : ℕ))
    (n := ((e (k - 1) : Nat.Primes) : ℕ) * ((h (k - 1) : Nat.Primes) : ℕ)) _ fun θ => ?_
  rw [level_mul (e k).2.ne_zero (h k).2.ne_zero, level_mul (e (k - 1)).2.ne_zero (h (k - 1)).2.ne_zero, Record.level_prime,
    Record.level_prime, Record.level_prime, Record.level_prime, freshRecordShift_symm_line, freshRecordShift_symm_record e h he θ hk]

/-- **When its mode passes, the pair is one quantum of the record mode.** -/
theorem evolved_pair_zero : evolved (freshRecordShift e h he) (pair e h 0) = quantum h (-1) := by
  refine koopman_level (m := ((e 0 : Nat.Primes) : ℕ) * ((h 0 : Nat.Primes) : ℕ)) (n := ((h (-1) : Nat.Primes) : ℕ)) _ fun θ => ?_
  have h0 : (freshRecordShift e h he).symm θ (e 0) = θ (e (-1)) := by rw [freshRecordShift_symm_line, zero_sub]
  rw [level_mul (e 0).2.ne_zero (h 0).2.ne_zero, Record.level_prime, Record.level_prime, Record.level_prime, h0,
    freshRecordShift_symm_place, ← fourier_add_point, add_neg_cancel_left]

/-- One step on, a quantum of a record mode that is not in place is a quantum of the record mode one place on. -/
theorem evolved_record {k : ℤ} (hk : k ≠ 0) : evolved (freshRecordShift e h he) (quantum h k) = quantum h (k - 1) :=
  koopman_lev (freshRecordShift e h he).symm fun θ => freshRecordShift_symm_record e h he θ hk

theorem evolved_pow_pair {k : ℤ} {n : ℕ} (hn : (n : ℤ) ≤ k) : (evolved (freshRecordShift e h he) ^ n) (pair e h k) = pair e h (k - n) := by
  induction n generalizing k with
  | zero => rw [pow_zero, Nat.cast_zero, sub_zero]; rfl
  | succ n ih =>
    rw [LinearIsometry.coe_pow, iterate_succ_apply, evolved_pair e h he (by omega : k ≠ 0), ← LinearIsometry.coe_pow,
      ih (by omega : (n : ℤ) ≤ k - 1)]
    congr 1
    push_cast
    ring

theorem evolved_pow_record {k : ℤ} (hk : k < 0) (n : ℕ) : (evolved (freshRecordShift e h he) ^ n) (quantum h k) = quantum h (k - n) := by
  induction n generalizing k with
  | zero => rw [pow_zero, Nat.cast_zero, sub_zero]; rfl
  | succ n ih =>
    rw [LinearIsometry.coe_pow, iterate_succ_apply, evolved_record e h he (by omega : k ≠ 0), ← LinearIsometry.coe_pow,
      ih (by omega : k - 1 < 0)]
    congr 1
    push_cast
    ring

/-- **After its mode has passed, the pair is one quantum of a record mode, which moves on along the line of record modes.** -/
theorem pair_in_record {k : ℤ} (hk : 0 ≤ k) {n : ℕ} (hn : k < n) :
    (evolved (freshRecordShift e h he) ^ n) (pair e h k) = quantum h (k - n) := by
  obtain ⟨j, rfl⟩ : ∃ j : ℕ, k = j := ⟨k.toNat, (Int.toNat_of_nonneg hk).symm⟩
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + (1 + j) := ⟨n - (1 + j), by omega⟩
  rw [evolved_add, evolved_add, evolved_pow_pair e h he le_rfl, sub_self, pow_one, evolved_pair_zero e h he,
    evolved_pow_record e h he (k := -1) (by norm_num)]
  congr 1
  push_cast
  ring

/-- A pair in view or still to come is in the view at every step. -/
theorem pair_kept {k : ℤ} (hk : 0 ≤ k) (n : ℕ) : (evolved (freshRecordShift e h he) ^ n) (pair e h k) ∈ view e := by
  by_cases hn : (n : ℤ) ≤ k
  · rw [evolved_pow_pair e h he hn]
    exact lev_mul_apart (not_passed e (by omega)) (off_passed e (record_off e he _))
  · rw [pair_in_record e h he hk (not_le.1 hn)]
    exact lev_apart (off_passed e (record_off e he _))

/-- **A mode together with its record mode is seen for good.** At every step the view sees all of the pair. -/
theorem pair_seen {k : ℤ} (hk : 0 ≤ k) (n : ℕ) :
    seen (fun n : ℕ => evolved (freshRecordShift e h he) ^ n) (view e) n (pair e h k) = (evolved (freshRecordShift e h he) ^ n) (pair e h k) := by
  show (view e).starProjection ((evolved (freshRecordShift e h he) ^ n) (pair e h k)) = _
  exact (Submodule.starProjection_eq_self_iff (K := view e)).2 (pair_kept e h he hk n)

theorem pair_ne_zero (k : ℤ) : pair e h k ≠ 0 := fun h0 => by
  have hm : ((e k : Nat.Primes) : ℕ) * ((h k : Nat.Primes) : ℕ) ≠ 0 := mul_ne_zero (e k).2.ne_zero (h k).2.ne_zero
  have h1 : coef (((e k : Nat.Primes) : ℕ) * ((h k : Nat.Primes) : ℕ)) (pair e h k) = 1 := by
    rw [pair, coef_lev hm hm, ite_eq_left rfl]
  rw [h0, map_zero] at h1
  exact zero_ne_one h1

/-- What the view sees of the pair has the pair's length at every step. -/
theorem norm_pair_seen {k : ℤ} (hk : 0 ≤ k) (n : ℕ) :
    ‖seen (fun n : ℕ => evolved (freshRecordShift e h he) ^ n) (view e) n (pair e h k)‖ = ‖pair e h k‖ := by
  rw [pair_seen e h he hk n]
  exact (evolved (freshRecordShift e h he) ^ n).norm_map _

/-- **A quantum of the mode by itself is lost when the mode passes.** -/
theorem mode_lost (n : ℕ) : seen (fun n : ℕ => evolved (freshRecordShift e h he) ^ n) (view e) (n + 1) (quantum e 0) = 0 :=
  lost (shiftsLine_freshRecordShift e h he) n

/-- **A quantum that the record mode in place held by itself is lost when the mode in view is recorded in it.** -/
theorem alone_lost (n : ℕ) : seen (fun n : ℕ => evolved (freshRecordShift e h he) ^ n) (view e) (n + 1) (quantum h 0) = 0 :=
  lost_of_shifted_back (shiftsLine_freshRecordShift e h he) (off_passed e (record_off e he 0)) (he (-1) (-1)) (freshRecordShift_symm_place e h he) n

/-- The prime modes have two such lines. -/
theorem two_lines : ∃ e h : ℤ ↪ Nat.Primes, ∀ j k, h j ≠ e k := by
  obtain ⟨E⟩ : Nonempty (ℤ ⊕ ℤ ≃ Nat.Primes) := nonempty_equiv_of_countable
  exact ⟨⟨fun k => E (Sum.inl k), fun a b hab => Sum.inl_injective (E.injective hab)⟩,
    ⟨fun k => E (Sum.inr k), fun a b hab => Sum.inr_injective (E.injective hab)⟩, fun j k hjk => Sum.inr_ne_inl (E.injective hjk)⟩

end

end DimensionalUnification.RecordShift

#print axioms DimensionalUnification.RecordShift.shiftsLine_freshRecordShift
#print axioms DimensionalUnification.RecordShift.pair_seen
#print axioms DimensionalUnification.RecordShift.pair_in_record
#print axioms DimensionalUnification.RecordShift.evolved_pair
#print axioms DimensionalUnification.RecordShift.evolved_pair_zero
#print axioms DimensionalUnification.RecordShift.mode_lost
#print axioms DimensionalUnification.RecordShift.alone_lost
#print axioms DimensionalUnification.RecordShift.norm_pair_seen
#print axioms DimensionalUnification.RecordShift.pair_ne_zero
#print axioms DimensionalUnification.RecordShift.two_lines
