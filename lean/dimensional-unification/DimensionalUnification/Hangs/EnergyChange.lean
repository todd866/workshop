import DimensionalUnification.Hangs.EigenstateMaps

/-!
# Irreversible dynamics of a view does not conserve energy

The whole's own evolution multiplies the level `n` by a phase at the frequency `log n`, its energy (`Levels.level_flow`). A change of the whole
conserves energy when it commutes with the evolution.

* `commutes_is_phaseShift`: **a continuous change of the whole's states that conserves energy is a phase shift.** Each mode is phase-shifted by a
  fixed amount, and that is all. It is not assumed that the change is additive, or that it maps eigenstates to eigenstates. What is used is that the
  orbit of the evolution is dense in the states of the whole (`Whole.dense_flow_tail`).
* `phaseShift_not_dissipative`, `commuting_not_dissipative`: under a phase shift every wave is recurrent, so nothing leaves a view that has
  autonomous dynamics.
* `irreversible_not_energy_conserving`: **so a change that gives some view irreversible dynamics does not conserve energy.**

**Along a line that is shifted.** `lineShift_changes_energy`: no shift of a line conserves energy. `step_changes_energy`: at each step the quantum
that is shifted has a different energy. `line_unbounded`: and along the line the energy has no bound, both ways. The modes of a line are all
different primes, and only finitely many primes lie below any bound.

**How this is meant.** The energy levels of the whole are not degenerate (`one_level_each_energy`). So nothing can be shifted at one energy: a step
that moves a quantum from one mode to another changes its energy. Irreversible dynamics is not a symmetry of the whole's evolution, and that
evolution does not give it (`AutonomousView.evolution_not_dissipative`).

**What is taken.** That the step is a continuous change of the whole's states. **Not shown.** Where the energy comes from and where it goes: at one
step it may go up, and at another down. How little will do. The same for a step that is not a change of the states.
-/

namespace DimensionalUnification.EnergyChange

open MeasureTheory Function
open DimensionalUnification.Whole DimensionalUnification.Levels
open DimensionalUnification.WholeMaking (Amp)
open DimensionalUnification.NonnegativeEnergy (lev phaseShift)
open DimensionalUnification.AutonomousView (Autonomous)
open DimensionalUnification.LineShift DimensionalUnification.EigenstateMaps

noncomputable section

/-! ## A change that conserves energy -/

/-- **THEOREM (a change that conserves energy is a phase shift).** Let a continuous change of the whole's states commute with the whole's own
evolution. Then it phase-shifts each mode by a fixed amount. -/
theorem commutes_is_phaseShift {g : State → State} (hc : Continuous g) (h : ∀ (t : ℝ) (θ : State), g (flow t + θ) = flow t + g θ) (θ : State) :
    g θ = g 0 + θ := by
  have hd : Dense (Set.range flow) := (dense_flow_tail 0).mono (Set.image_subset_range _ _)
  have hcl : IsClosed {u : State | g u = u + g 0} := isClosed_eq hc (continuous_id.add continuous_const)
  have hsub : Set.range flow ⊆ {u : State | g u = u + g 0} := by
    rintro _ ⟨t, rfl⟩
    have h1 := h t 0
    rw [add_zero] at h1
    exact h1
  have key : g θ = θ + g 0 := hcl.closure_subset_iff.2 hsub (hd θ)
  rw [key, add_comm]

/-- The step in which no mode is moved is the phase shift. -/
theorem evolvedShifted_one (u : State) : evolvedShifted (permuteModes 1) u = phaseShift u :=
  LinearIsometry.ext fun ψ => by
    show phaseShift u (koopman (permuteModes 1).symm (keeps (permuteModes 1).symm) ψ) = phaseShift u ψ
    rw [koopman_congr (funext fun θ => funext fun p => rfl : ⇑(permuteModes 1).symm = id) _ (MeasurePreserving.id haar)]
    exact congrArg (phaseShift u) (Lp.compMeasurePreserving_id_apply ψ)

/-- **Under a phase shift every wave is recurrent**: as near to itself as we like, after any number of steps. -/
theorem phaseShift_recurrent (u : State) (ψ : Amp) {ε : ℝ} (hε : 0 < ε) (L : ℕ) : ∃ s : ℕ, ‖(phaseShift u ^ (s + L)) ψ - ψ‖ < ε := by
  have h := recurrent 1 u (fun p => ⟨1, one_ne_zero, by rw [pow_one]; rfl⟩) ψ hε L
  rw [evolvedShifted_one] at h
  exact h

/-- **So nothing leaves a view that has autonomous dynamics.** -/
theorem phaseShift_not_dissipative (u : State) (H : Submodule ℂ Amp) [H.HasOrthogonalProjection] (h : Autonomous (fun n : ℕ => phaseShift u ^ n) H) {ψ : Amp}
    (hψ : ψ ∈ H) (n : ℕ) : (phaseShift u ^ n) ψ ∈ H :=
  AutonomousView.recurrent_not_dissipative _ H h hψ (fun _ hε a => phaseShift_recurrent u ψ hε a) n

/-- **THEOREM (a change that conserves energy gives no view irreversible dynamics).** -/
theorem commuting_not_dissipative {g : State → State} (hc : Continuous g) (hm : MeasurePreserving g haar haar)
    (h : ∀ (t : ℝ) (θ : State), g (flow t + θ) = flow t + g θ) (H : Submodule ℂ Amp) [H.HasOrthogonalProjection]
    (hl : Autonomous (fun n : ℕ => koopman g hm ^ n) H) {ψ : Amp} (hψ : ψ ∈ H) (n : ℕ) : (koopman g hm ^ n) ψ ∈ H := by
  have e : koopman g hm = phaseShift (g 0) := LinearIsometry.ext fun φ =>
    koopman_congr (funext fun θ => commutes_is_phaseShift hc h θ : g = (g 0 + ·)) hm (measurePreserving_add_left haar (g 0)) φ
  rw [e] at hl ⊢
  exact phaseShift_not_dissipative (g 0) H hl hψ n

/-- **THEOREM (irreversible dynamics does not conserve energy).** Let waves be composed with a continuous change of the whole's states, and let some
view have autonomous dynamics that lose norm. Then the change does not commute with the whole's own evolution. -/
theorem irreversible_not_energy_conserving {g : State → State} (hc : Continuous g) (hm : MeasurePreserving g haar haar)
    (h : ∃ (H : Submodule ℂ Amp) (_ : H.HasOrthogonalProjection), Autonomous (fun n : ℕ => koopman g hm ^ n) H ∧
      ∃ ψ ∈ H, ∃ n : ℕ, (koopman g hm ^ n) ψ ∉ H) : ∃ (t : ℝ) (θ : State), g (flow t + θ) ≠ flow t + g θ := by
  by_contra hall
  have hcomm : ∀ (t : ℝ) (θ : State), g (flow t + θ) = flow t + g θ := fun t θ => by
    by_contra hne
    exact hall ⟨t, θ, hne⟩
  obtain ⟨H, _, hl, ψ, hψ, n, hn⟩ := h
  exact hn (commuting_not_dissipative hc hm hcomm H hl hψ n)

/-! ## Along a line that is shifted -/

/-- **No shift of a line conserves energy.** -/
theorem lineShift_changes_energy {e : ℤ ↪ Nat.Primes} {f : State ≃ₜ+ State} (hf : ShiftsLine e f) :
    ∃ (t : ℝ) (θ : State), f (flow t + θ) ≠ flow t + f θ := by
  classical
  by_contra hall
  have hcomm : ∀ (t : ℝ) (θ : State), f (flow t + θ) = flow t + f θ := fun t θ => by
    by_contra hne
    exact hall ⟨t, θ, hne⟩
  obtain ⟨θ, a1, a0⟩ : ∃ θ : State, θ (e 1) = ((Real.pi : ℝ) : ModePhase) ∧ θ (e 0) = 0 :=
    ⟨update 0 (e 1) ((Real.pi : ℝ) : ModePhase), update_self _ _ _, by
      rw [update_of_ne fun h => by have := e.injective h; omega]
      rfl⟩
  have h2 : f θ (e 0) = θ (e 1) := by
    have h3 := hf.line θ 0
    rw [zero_add] at h3
    exact h3
  have h1 : f θ (e 0) = f 0 (e 0) + θ (e 0) := congrFun (commutes_is_phaseShift f.continuous hcomm θ) (e 0)
  rw [h2, a1, a0, map_zero, Pi.zero_apply, add_zero] at h1
  exact half_ne_zero h1

/-- **The energy levels of the whole are not degenerate.** -/
theorem one_level_each_energy {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (h : Real.log m = Real.log n) : m = n := by
  have h1 : (m : ℝ) = n := Real.log_injOn_pos (Set.mem_Ioi.2 (by exact_mod_cast Nat.pos_of_ne_zero hm))
    (Set.mem_Ioi.2 (by exact_mod_cast Nat.pos_of_ne_zero hn)) h
  exact_mod_cast h1

/-- **At each step the quantum that is shifted has a different energy.** By `LineShift.evolved_quantum` it is a quantum of the mode `e k` before the
step and of the mode `e (k - 1)` after. -/
theorem step_changes_energy (e : ℤ ↪ Nat.Primes) (k : ℤ) :
    Real.log ((e (k - 1) : Nat.Primes) : ℕ) ≠ Real.log ((e k : Nat.Primes) : ℕ) := fun h => by
  have h1 := e.injective (Subtype.ext (one_level_each_energy (e (k - 1)).2.ne_zero (e k).2.ne_zero h))
  omega

/-- **Along a line of modes the energy has no bound, both ways.** -/
theorem line_unbounded (e : ℤ ↪ Nat.Primes) (E : ℝ) : ∃ N : ℕ, ∀ k : ℤ, N ≤ k.natAbs → E < Real.log ((e k : Nat.Primes) : ℕ) := by
  classical
  obtain ⟨B, hB⟩ : ∃ B : ℕ, Real.exp E < B := exists_nat_gt _
  have hfin : {k : ℤ | ((e k : Nat.Primes) : ℕ) ≤ B}.Finite :=
    Set.Finite.of_injOn (f := fun k : ℤ => ((e k : Nat.Primes) : ℕ)) (t := (↑(Finset.range (B + 1)) : Set ℕ))
      (fun k hk => Finset.mem_coe.2 (Finset.mem_range.2 (Nat.lt_succ_of_le hk)))
      (fun j _ k _ hjk => e.injective (Subtype.ext hjk)) (Finset.finite_toSet _)
  refine ⟨hfin.toFinset.sup Int.natAbs + 1, fun k hk => ?_⟩
  have hlt : B < ((e k : Nat.Primes) : ℕ) := by
    by_contra hle
    have hmem : k ∈ hfin.toFinset := hfin.mem_toFinset.2 (not_lt.1 hle)
    have h1 := Finset.le_sup (f := Int.natAbs) hmem
    omega
  rw [Real.lt_log_iff_exp_lt (by exact_mod_cast (e k).2.pos)]
  exact hB.trans (by exact_mod_cast hlt)

end

end DimensionalUnification.EnergyChange

#print axioms DimensionalUnification.EnergyChange.commutes_is_phaseShift
#print axioms DimensionalUnification.EnergyChange.phaseShift_not_dissipative
#print axioms DimensionalUnification.EnergyChange.commuting_not_dissipative
#print axioms DimensionalUnification.EnergyChange.irreversible_not_energy_conserving
#print axioms DimensionalUnification.EnergyChange.lineShift_changes_energy
#print axioms DimensionalUnification.EnergyChange.one_level_each_energy
#print axioms DimensionalUnification.EnergyChange.step_changes_energy
#print axioms DimensionalUnification.EnergyChange.line_unbounded
