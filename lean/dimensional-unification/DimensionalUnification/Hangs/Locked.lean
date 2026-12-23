import DimensionalUnification.Hangs.Record

/-!
# Locking two parts of the whole, by a change that can be undone

Two prime modes drift apart, since each turns at its own rate. How could they come into step and stay there, if every change of the whole can
be undone? This file says what that takes. The **lead** of `q` over `p` is how far `q` is ahead.

* `no_free_lock`: **reversible change alone brings nothing into step.** Let a change keep the measure of the whole. As much of the whole has
  its lead in a given window after the change as before it.
* `lock`: so the lead has to go somewhere. Take a third mode `r`, and exchange its phase with the lead. Now `q` leads `p` by the phase that `r`
  had (`lead_lock`), and `r` holds the old lead (`holds_lead`). Do it twice and all is as it was (`lock_lock`).
* `pair_cannot_undo`: **for the pair it cannot be undone, and for the whole it can.** Nothing that is read from `p` and `q` alone gives the
  old lead back.
* `loop_closes_iff`: **the loop stays open.** Lock, and unlock at once, and the loop closes. Let the whole's history run in between, and it
  does not: `q` is off by `t (log p + log r - log q)`, and `r` by as much the other way. `loop_opens`: there are such labels after every label.
* `lead_run`: **it holds against any disturbance.** Disturb the whole in any way that only turns the modes not used yet, and lock again with
  one of those. Repeat without end. The lead after each lock is set by the mode just used, whatever the disturbances were. The drift of the
  whole's own history is one such disturbance (`history_spares`).
* `used_mode_fails`: a mode can be used once. Use it again, and the lead that was put away comes back.
* `always_room`: so this goes on for ever only where there is no end of modes. The infinite whole has them.

This is hysteresis as the programme means it: a loop that does not close, inside a whole where every step can be undone. Moving what is not
wanted into fresh parts is how reversible computers work (Bennett, 1973), and this is a bridge to that.

**What is taken.** That the exchange happens, with which modes, and when. It is put in by hand. The whole's own history does not do it, and
its modes do not act on each other. As a change of phases the exchange is a relabelling, as the smooth writing in `Record` is: `q` comes to
stand where the composite `p r` stood. `r` comes to wind as `q / p`, which goes backwards for `p`, so this is not a change within the states
of `ForwardOnly`.

**Not shown.** That the two come into step from anywhere. The lead is as good as the fresh mode is: if that one stood ready, near zero, the
two are in step, and if not they are not. By `no_free_lock` that readiness cannot be had for nothing. Nor that it takes more to undo a lock
than to make one: the same exchange does both, and what differs is that undoing it has to reach the mode that was used.
-/

namespace DimensionalUnification.Locked

open MeasureTheory Function
open DimensionalUnification.Whole

noncomputable section

/-- How far `q` is ahead of `p`. -/
def lead (p q : Nat.Primes) (θ : State) : ModePhase := θ q - θ p

theorem continuous_lead (p q : Nat.Primes) : Continuous (lead p q) := (continuous_apply q).sub (continuous_apply p)

/-- **THEOREM** (no free lock). A change that keeps the measure of the whole brings no more of it into a window of leads than was there. -/
theorem no_free_lock {T : State → State} (hT : MeasurePreserving T haar haar) (p q : Nat.Primes) {A : Set ModePhase}
    (hA : MeasurableSet A) : haar {θ | lead p q (T θ) ∈ A} = haar {θ | lead p q θ ∈ A} :=
  hT.measure_preimage ((continuous_lead p q).measurable hA).nullMeasurableSet

/-! ## The exchange -/

/-- Exchange the lead of `q` over `p` with the phase of `r`. -/
def lock (p q r : Nat.Primes) (θ : State) : State := update (update θ r (θ q - θ p)) q (θ p + θ r)

variable {p q r : Nat.Primes}

theorem lock_q (θ : State) : lock p q r θ q = θ p + θ r := update_self ..

theorem lock_r (hqr : q ≠ r) (θ : State) : lock p q r θ r = θ q - θ p := by
  rw [lock, update_of_ne hqr.symm, update_self]

theorem lock_other {s : Nat.Primes} (hq : s ≠ q) (hr : s ≠ r) (θ : State) : lock p q r θ s = θ s := by
  rw [lock, update_of_ne hq, update_of_ne hr]

/-- After it, `q` leads by what `r` stood at. -/
theorem lead_lock (hpq : p ≠ q) (hpr : p ≠ r) (θ : State) : lead p q (lock p q r θ) = θ r := by
  rw [lead, lock_q, lock_other hpq hpr, add_sub_cancel_left]

/-- And `r` holds the old lead. -/
theorem holds_lead (hqr : q ≠ r) (θ : State) : lock p q r θ r = lead p q θ := lock_r hqr θ

/-- **Twice is nothing.** -/
theorem lock_lock (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (θ : State) : lock p q r (lock p q r θ) = θ := by
  funext s
  by_cases hq : s = q
  · subst hq
    rw [lock_q, lock_other hpq hpr, lock_r hqr, add_sub_cancel]
  · by_cases hr : s = r
    · subst hr
      rw [lock_r hqr, lock_q, lock_other hpq hpr, add_sub_cancel_left]
    · rw [lock_other hq hr, lock_other hq hr]

theorem lock_add (hqr : q ≠ r) (θ φ : State) : lock p q r (θ + φ) = lock p q r θ + lock p q r φ := by
  funext s
  rw [Pi.add_apply]
  by_cases hq : s = q
  · subst hq
    simp only [lock_q, Pi.add_apply]
    abel
  · by_cases hr : s = r
    · subst hr
      simp only [lock_r hqr, Pi.add_apply]
      abel
    · simp only [lock_other hq hr, Pi.add_apply]

theorem continuous_lock : Continuous (lock p q r) :=
  (continuous_id.update r ((continuous_apply q).sub (continuous_apply p))).update q ((continuous_apply p).add (continuous_apply r))

/-- The exchange as a reversible change of the whole. -/
def lockEquiv (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) : State ≃ₜ+ State where
  toFun := lock p q r
  invFun := lock p q r
  left_inv := lock_lock hpq hpr hqr
  right_inv := lock_lock hpq hpr hqr
  map_add' := lock_add hqr
  continuous_toFun := continuous_lock
  continuous_invFun := continuous_lock

theorem measurePreserving_lock (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) : MeasurePreserving (lock p q r) haar haar := by
  have := ContinuousAddEquiv.isAddHaarMeasure_map haar (lockEquiv hpq hpr hqr)
  exact ⟨continuous_lock.measurable, Measure.isAddHaarMeasure_eq_of_isProbabilityMeasure (haar.map (lockEquiv hpq hpr hqr)) haar⟩

/-! ## Undone for the whole, and not for the pair -/

theorem exists_phase_ne_zero : ∃ x : ModePhase, x ≠ 0 := by
  refine ⟨((Real.pi : ℝ) : ModePhase), fun h => ?_⟩
  obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff _).mp h
  rw [zsmul_eq_mul] at hk
  have h1 : (k : ℝ) * 2 = 1 := mul_right_cancel₀ Real.pi_ne_zero (by linarith)
  have h2 : k * 2 = 1 := by exact_mod_cast h1
  omega

/-- **THEOREM** (the pair cannot undo it). Nothing read from the two modes alone gives the old lead back. -/
theorem pair_cannot_undo (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    ¬∃ g : ModePhase → ModePhase → ModePhase, ∀ θ, g (lock p q r θ p) (lock p q r θ q) = lead p q θ := by
  rintro ⟨g, hg⟩
  obtain ⟨x, hx⟩ := exists_phase_ne_zero
  have h0 := hg 0
  have h1 := hg (Pi.single q x)
  rw [lock_other hpq hpr, lock_q, lead] at h0 h1
  rw [Pi.single_eq_of_ne hpq, Pi.single_eq_of_ne hqr.symm, Pi.single_eq_same] at h1
  simp only [Pi.zero_apply, sub_zero] at h0 h1
  exact hx (h1.symm.trans h0)

/-! ## The loop -/

/-- What the loop fails to close by, when the history runs to the label `t` in between. -/
def gap (p q r : Nat.Primes) (t : ℝ) : ModePhase := flow t p + flow t r - flow t q

/-- Lock, let the history run, and unlock. Then `q` is off by the gap, and `r` by as much the other way. -/
theorem loop_eq (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (t : ℝ) (θ : State) :
    lock p q r (flow t + lock p q r θ) = flow t + θ + (Pi.single q (gap p q r t) - Pi.single r (gap p q r t)) := by
  rw [lock_add hqr, lock_lock hpq hpr hqr]
  funext s
  simp only [Pi.add_apply, Pi.sub_apply]
  by_cases hq : s = q
  · subst hq
    rw [lock_q, Pi.single_eq_same, Pi.single_eq_of_ne hqr, gap]
    abel
  · by_cases hr : s = r
    · subst hr
      rw [lock_r hqr, Pi.single_eq_same, Pi.single_eq_of_ne hq, gap]
      abel
    · rw [lock_other hq hr, Pi.single_eq_of_ne hq, Pi.single_eq_of_ne hr, sub_zero, add_zero]

/-- **THEOREM** (when the loop closes). It closes exactly at the labels where the gap is zero. At the label `0` it is. -/
theorem loop_closes_iff (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (t : ℝ) (θ : State) :
    lock p q r (flow t + lock p q r θ) = flow t + θ ↔ gap p q r t = 0 := by
  rw [loop_eq hpq hpr hqr, add_eq_left]
  constructor
  · intro h
    have := congrFun h q
    rwa [Pi.sub_apply, Pi.single_eq_same, Pi.single_eq_of_ne hqr, sub_zero] at this
  · intro h
    rw [h, Pi.single_zero, Pi.single_zero, sub_zero]

/-- **THEOREM** (the loop stays open). After every label there is one at which it does not close. -/
theorem loop_opens (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (a : ℝ) (θ : State) :
    ∃ t > a, lock p q r (flow t + lock p q r θ) ≠ flow t + θ := by
  have hi : Injective ![p, q, r] := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [hpq, hpr, hqr, hpq.symm, hpr.symm, hqr.symm]
  let G : (Fin 3 → ModePhase) → ModePhase := fun x => x 0 + x 2 - x 1
  have hG : Continuous G := ((continuous_apply 0).add (continuous_apply 2)).sub (continuous_apply 1)
  obtain ⟨x, hx⟩ := exists_phase_ne_zero
  obtain ⟨y, hy, t, ht, rfl⟩ := (dense_reading hi (a + 1)).inter_open_nonempty {y | G y ≠ 0} (isOpen_ne_fun hG continuous_const)
    ⟨![x, 0, 0], by simpa [G] using hx⟩
  exact ⟨t, (lt_add_one a).trans_le ht, fun h => hy ((loop_closes_iff hpq hpr hqr t θ).mp h)⟩

/-! ## Again and again -/

/-- Disturb the whole by `K n`, lock with the mode `r n`, and go on. -/
def run (p q : Nat.Primes) (r : ℕ → Nat.Primes) (K : ℕ → State → State) : ℕ → State → State
  | 0, θ => θ
  | n + 1, θ => lock p q (r n) (K n (run p q r K n θ))

/-- The disturbances may do anything, but the modes not used yet are only turned, each by a set amount. -/
def Spares (r : ℕ → Nat.Primes) (K : ℕ → State → State) (a : ℕ → ℕ → ModePhase) : Prop :=
  ∀ n m, n ≤ m → ∀ θ, K n θ (r m) = θ (r m) + a n m

variable {f : ℕ → Nat.Primes} {K : ℕ → State → State} {a : ℕ → ℕ → ModePhase}

/-- The whole's own history is such a disturbance. -/
theorem history_spares (f : ℕ → Nat.Primes) (t : ℕ → ℝ) : Spares f (fun n θ => flow (t n) + θ) fun n m => flow (t n) (f m) :=
  fun n m _ θ => add_comm (flow (t n) (f m)) (θ (f m))

/-- A mode not used yet has only been turned. -/
theorem run_fresh (hf : Injective f) (hq : ∀ n, f n ≠ q) (hK : Spares f K a) (θ : State) (n : ℕ) :
    ∀ m, n ≤ m → run p q f K n θ (f m) = θ (f m) + ∑ k ∈ Finset.range n, a k m := by
  induction n with
  | zero => intro m _; rw [run, Finset.range_zero, Finset.sum_empty, add_zero]
  | succ n ih =>
    intro m hm
    rw [run, lock_other (hq m) (fun h => (Nat.lt_of_succ_le hm).ne' (hf h)), hK n m (Nat.le_of_succ_le hm), ih m (Nat.le_of_succ_le hm),
      Finset.sum_range_succ, add_assoc]

/-- **THEOREM** (it holds). After each lock the lead is what the mode just used stood at, with its own turning. The disturbances do not enter,
and neither does the lead at the start. -/
theorem lead_run (hpq : p ≠ q) (hf : Injective f) (hp : ∀ n, f n ≠ p) (hq : ∀ n, f n ≠ q) (hK : Spares f K a) (θ : State) (n : ℕ) :
    lead p q (run p q f K (n + 1) θ) = θ (f n) + ∑ k ∈ Finset.range (n + 1), a k n := by
  rw [run, lead_lock hpq (hp n).symm, hK n n le_rfl, run_fresh hf hq hK θ n n le_rfl, Finset.sum_range_succ, add_assoc]

/-- What was disturbed is not lost: the mode just used holds it. -/
theorem holds_disturbance (hq : ∀ n, f n ≠ q) (θ : State) (n : ℕ) :
    run p q f K (n + 1) θ (f n) = lead p q (K n (run p q f K n θ)) := holds_lead (hq n).symm _

/-- **THEOREM** (once only). Lock twice with one mode, which is only turned in between. The lead that was put away comes back. -/
theorem used_mode_fails (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) {D : State → State} {b : ModePhase} (hD : ∀ θ, D θ r = θ r + b)
    (θ : State) : lead p q (lock p q r (D (lock p q r θ))) = lead p q θ + b := by
  rw [lead_lock hpq hpr, hD, holds_lead hqr]

/-- **There is always room**: the whole has modes for this without end. -/
theorem always_room (p q : Nat.Primes) : ∃ f : ℕ → Nat.Primes, Injective f ∧ (∀ n, f n ≠ p) ∧ ∀ n, f n ≠ q := by
  have : Infinite ↥({p, q} : Set Nat.Primes)ᶜ := (Set.toFinite _).infinite_compl.to_subtype
  let g := Infinite.natEmbedding ↥({p, q} : Set Nat.Primes)ᶜ
  exact ⟨fun n => g n, Subtype.val_injective.comp g.injective, fun n h => (g n).2 (Or.inl h), fun n h => (g n).2 (Or.inr h)⟩

end

end DimensionalUnification.Locked

#print axioms DimensionalUnification.Locked.no_free_lock
#print axioms DimensionalUnification.Locked.pair_cannot_undo
#print axioms DimensionalUnification.Locked.loop_opens
#print axioms DimensionalUnification.Locked.lead_run
#print axioms DimensionalUnification.Locked.measurePreserving_lock
#print axioms DimensionalUnification.Locked.always_room
