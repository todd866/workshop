import DimensionalUnification.Hangs.RecordShift
import DimensionalUnification.Hangs.Hysteresis

/-!
# A change that maps energy eigenstates to eigenstates can only permute the modes

`LineShift` takes it that a line of prime modes is shifted. This file shows where that comes from. Among the invertible changes of the whole's
states that map each energy eigenstate to an eigenstate, permuting the prime modes, with phase shifts, is the only thing there is.

**The condition.** A change of the states maps eigenstates to eigenstates when each level, composed with the change, is one level again, times a
constant (`MapsEigenstates`). The levels are the energy eigenstates (`Levels`).

**What such a change is.**
* `permutes_modes`: let the change be undone by another, and let both map eigenstates to eigenstates. Then there is a permutation of the prime
  modes, and each mode takes the phase of the mode that it is sent to, phase-shifted by a fixed amount. It is not assumed that the change is
  additive, or that it is continuous.
* `mapsEigenstates_iff`: every change of that form does map eigenstates to eigenstates, both ways. `is_step`: so each one is a step of `LineShift`
  with a phase shift, for the permutation `permuteModes`.
* So no such change moves one mode by the phase of another (`not_both_of_shifted_back`). `recordShift_not_both`, `freshRecordShift_not_both`: the
  recording steps of `LineShift` and of `RecordShift` do not map eigenstates to eigenstates both ways. They do one way
  (`recordShift_mapsEigenstates`, `freshRecordShift_mapsEigenstates`), and it is the inverse that does not (`recordShift_symm_not`,
  `freshRecordShift_symm_not`).
* `lock_mapsEigenstates_iff`: a lock of `Hysteresis` maps eigenstates to eigenstates exactly when it is a transposition of two modes. A lock on a
  relation between several modes makes waves with negative winding numbers. It is there when winding numbers may have either sign. In the forward
  whole any one wave can be had as near as we like, once its levels are raised, and that costs energy (`NonnegativeEnergy.forward_near`).

**When it gives irreversible dynamics.** `irreversible_iff`, `irreversible_change_iff`: such a change gives some view autonomous dynamics that lose
norm, exactly when some mode has an infinite orbit under the permutation.
* `shiftsLine_permuteModes`: if the orbit of a mode is infinite, its modes, in order, make a line (`orbitLine`), and that line is shifted. So all of
  `LineShift` holds for it, and it holds with a phase shift at each step too (`LineShift.view_autonomous_shifted`, `LineShift.lost_shifted`).
* `recurrent`, `all_recurrent_not_dissipative`: if every orbit is finite, every wave is recurrent, so nothing leaves a view that has autonomous
  dynamics. The whole's own evolution is the case in which no mode moves (`AutonomousView.evolution_not_dissipative`).
* `irreversible_forward_iff`: **the same inside the forward whole.** There too some view has irreversible dynamics exactly when some mode has an
  infinite orbit. The step keeps the forward whole (`evolvedShifted_forward`), so energy is never negative in it, before or after.

**How this is meant.** That a line is shifted is no longer taken. For an invertible change that maps eigenstates to eigenstates, a view gets
irreversible dynamics from one thing only: some mode has an infinite orbit.

**What is taken.** That the step is a change of the whole's states, so that the product of two waves goes to the product. That it can be undone.
That it maps eigenstates to eigenstates. **Not shown.** Which modes have infinite orbits, that is, what the permutation is. The same for a step that
keeps the forward whole and takes a level to a superposition of several, or one that is not a change of the states. A displacement of one mode is
such a step (`PrimeOscillator`). That space and time are such a view.

That a relabelling of the levels which keeps products takes primes to primes is `NonnegativeEnergy.parts_are_primes`. Here the keeping of products
is not taken: it follows from the step being a change of the states (`keeps_products`). The irreversible half is the bilateral shift of `LineShift`
again.
-/

namespace DimensionalUnification.EigenstateMaps

open MeasureTheory Function Filter
open DimensionalUnification.Whole DimensionalUnification.Levels
open DimensionalUnification.WholeMaking (Amp)
open DimensionalUnification.NonnegativeEnergy (lev coef coef_lev memLp_level phaseShift phaseShift_forward level_one forward)
open DimensionalUnification.AutonomousView (Autonomous seen)
open DimensionalUnification.LineShift
open scoped InnerProductSpace Topology

noncomputable section

/-! ## The levels are distinct -/

theorem level_zero (n : ℕ) : level n (0 : State) = 1 := by
  rw [level_apply]
  exact Finset.prod_eq_one fun p _ => fourier_eval_zero _

theorem level_ne_zero (n : ℕ) (θ : State) : level n θ ≠ 0 := fun h => by
  have h1 := level_norm n θ
  rw [h, zero_mul] at h1
  exact zero_ne_one h1

/-- **Levels are different waves**: two levels that agree up to a factor are the same level. -/
theorem level_unique {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) {a b : ℂ} (ha : a ≠ 0) (h : ∀ θ, a * level m θ = b * level n θ) :
    m = n := by
  by_contra hmn
  have he : a • lev m = b • lev n := by
    rw [lev, lev, ← MemLp.toLp_const_smul, ← MemLp.toLp_const_smul]
    exact MemLp.toLp_congr _ _ (.of_forall h)
  have h1 : coef m (a • lev m) = coef m (b • lev n) := congrArg (coef m) he
  rw [map_smul, map_smul, coef_lev hm hm, coef_lev hm hn, ite_eq_left rfl, ite_eq_right hmn, smul_zero, smul_eq_mul, mul_one] at h1
  exact ha h1

/-! ## A change that maps eigenstates to eigenstates -/

/-- **A change maps eigenstates to eigenstates** when each level, composed with the change, is one level again, times a constant. -/
def MapsEigenstates (f : State → State) : Prop :=
  ∀ n : ℕ, n ≠ 0 → ∃ m : ℕ, m ≠ 0 ∧ ∃ c : ℂ, ∀ θ, level n (f θ) = c * level m θ

theorem factor_ne_zero {f : State → State} {m n : ℕ} {c : ℂ} (h : ∀ θ, level n (f θ) = c * level m θ) : c ≠ 0 := fun h0 => by
  have h1 := h 0
  rw [h0, zero_mul] at h1
  exact level_ne_zero n _ h1

/-- The numbers of the levels after the change, and the factors. -/
theorem MapsEigenstates.numbers {f : State → State} (hf : MapsEigenstates f) :
    ∃ (S : ℕ → ℕ) (c : ℕ → ℂ), ∀ n, n ≠ 0 → S n ≠ 0 ∧ ∀ θ, level n (f θ) = c n * level (S n) θ := by
  have h : ∀ n : ℕ, ∃ m : ℕ, ∃ c : ℂ, n ≠ 0 → m ≠ 0 ∧ ∀ θ, level n (f θ) = c * level m θ := fun n => by
    by_cases hn : n = 0
    · exact ⟨0, 0, fun h => absurd hn h⟩
    · obtain ⟨m, hm, c, hc⟩ := hf n hn
      exact ⟨m, c, fun _ => ⟨hm, hc⟩⟩
  choose S c hS using h
  exact ⟨S, c, hS⟩

/-- **The numbers keep products**, since the product of two waves goes to the product. -/
theorem keeps_products {f : State → State} {S : ℕ → ℕ} {c : ℕ → ℂ}
    (hS : ∀ n, n ≠ 0 → S n ≠ 0 ∧ ∀ θ, level n (f θ) = c n * level (S n) θ) {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    S (m * n) = S m * S n := by
  have hmn : m * n ≠ 0 := mul_ne_zero hm hn
  refine level_unique (hS _ hmn).1 (mul_ne_zero (hS m hm).1 (hS n hn).1) (factor_ne_zero (hS _ hmn).2) (b := c m * c n) fun θ => ?_
  rw [← (hS _ hmn).2 θ, level_mul hm hn, (hS m hm).2 θ, (hS n hn).2 θ, level_mul (hS m hm).1 (hS n hn).1]
  ring

/-- A change that undoes another undoes what it did to the numbers. -/
theorem undoes {f g : State → State} (hfg : ∀ θ, f (g θ) = θ) {S T : ℕ → ℕ} {c d : ℕ → ℂ}
    (hS : ∀ n, n ≠ 0 → S n ≠ 0 ∧ ∀ θ, level n (f θ) = c n * level (S n) θ)
    (hT : ∀ n, n ≠ 0 → T n ≠ 0 ∧ ∀ θ, level n (g θ) = d n * level (T n) θ) {n : ℕ} (hn : n ≠ 0) : T (S n) = n := by
  refine (level_unique hn (hT _ (hS n hn).1).1 one_ne_zero (b := c n * d (S n)) fun θ => ?_).symm
  have h := (hS n hn).2 (g θ)
  rw [hfg, (hT _ (hS n hn).1).2 θ] at h
  rw [one_mul, h]
  ring

/-- Numbers that keep products and can be taken back take each prime to a prime. This is `NonnegativeEnergy.parts_are_primes`, for numbers given only
away from zero. -/
theorem prime_of_undo {S T : ℕ → ℕ} (hS0 : ∀ n, n ≠ 0 → S n ≠ 0) (hT : ∀ m n, m ≠ 0 → n ≠ 0 → T (m * n) = T m * T n)
    (TS : ∀ n, n ≠ 0 → T (S n) = n) (ST : ∀ n, n ≠ 0 → S (T n) = n) (S1 : S 1 = 1) (T1 : T 1 = 1) {p : ℕ} (hp : p.Prime) :
    (S p).Prime := by
  rw [← Nat.irreducible_iff_nat_prime, irreducible_iff]
  refine ⟨fun hu => ?_, fun a b hab => ?_⟩
  · rw [Nat.isUnit_iff] at hu
    have h := TS p hp.ne_zero
    rw [hu, T1] at h
    exact hp.ne_one h.symm
  · have ha : a ≠ 0 := fun h => hS0 p hp.ne_zero (by rw [hab, h, zero_mul])
    have hb : b ≠ 0 := fun h => hS0 p hp.ne_zero (by rw [hab, h, mul_zero])
    have h1 : p = T a * T b := by rw [← hT a b ha hb, ← hab, TS p hp.ne_zero]
    rcases ((Nat.irreducible_iff_nat_prime p).2 hp).isUnit_or_isUnit h1 with h | h
    · left
      rw [Nat.isUnit_iff] at h ⊢
      rw [← ST a ha, h, S1]
    · right
      rw [Nat.isUnit_iff] at h ⊢
      rw [← ST b hb, h, S1]

/-- **THEOREM (such a change only permutes the modes).** Let a change of the whole's states be undone by another, and let both map eigenstates to
eigenstates. Then there is a permutation of the prime modes such that each mode takes the phase of the mode that the permutation sends it to,
phase-shifted by a fixed amount. -/
theorem permutes_modes {f g : State → State} (hfg : ∀ θ, f (g θ) = θ) (hgf : ∀ θ, g (f θ) = θ) (hf : MapsEigenstates f) (hg : MapsEigenstates g) :
    ∃ σ : Equiv.Perm Nat.Primes, ∀ (θ : State) (p : Nat.Primes), f θ p = f 0 p + θ (σ p) := by
  obtain ⟨S, c, hS⟩ := hf.numbers
  obtain ⟨T, d, hT⟩ := hg.numbers
  have TS : ∀ n, n ≠ 0 → T (S n) = n := fun n hn => undoes hfg hS hT hn
  have ST : ∀ n, n ≠ 0 → S (T n) = n := fun n hn => undoes hgf hT hS hn
  have S1 : S 1 = 1 := by
    have h := keeps_products hS one_ne_zero one_ne_zero
    rw [mul_one] at h
    exact (mul_left_cancel₀ (hS 1 one_ne_zero).1 (by rw [mul_one]; exact h)).symm
  have T1 : T 1 = 1 := by
    have h := keeps_products hT one_ne_zero one_ne_zero
    rw [mul_one] at h
    exact (mul_left_cancel₀ (hT 1 one_ne_zero).1 (by rw [mul_one]; exact h)).symm
  have Sp : ∀ p : ℕ, p.Prime → (S p).Prime := fun p hp =>
    prime_of_undo (fun n hn => (hS n hn).1) (fun m n hm hn => keeps_products hT hm hn) TS ST S1 T1 hp
  have Tp : ∀ p : ℕ, p.Prime → (T p).Prime := fun p hp =>
    prime_of_undo (fun n hn => (hT n hn).1) (fun m n hm hn => keeps_products hS hm hn) ST TS T1 S1 hp
  refine ⟨⟨fun p => ⟨S p, Sp p p.2⟩, fun p => ⟨T p, Tp p p.2⟩, fun p => Subtype.ext (TS p p.2.ne_zero),
    fun p => Subtype.ext (ST p p.2.ne_zero)⟩, fun θ p => ?_⟩
  show f θ p = f 0 p + θ ⟨S p, Sp p p.2⟩
  have h := (hS p p.2.ne_zero).2
  have h0 : level (p : ℕ) (f 0) = c p := by rw [h 0, level_zero, mul_one]
  have e1 : level (S p) θ = fourier 1 (θ ⟨S p, Sp p p.2⟩) := Record.level_prime ⟨S p, Sp p p.2⟩ θ
  have h1 := h θ
  rw [← h0, Record.level_prime, Record.level_prime, e1, ← fourier_add_point, fourier_one, fourier_one] at h1
  exact AddCircle.injective_toCircle Real.two_pi_pos.ne' (Subtype.ext h1)

/-- A change that permutes the modes and phase-shifts each maps eigenstates to eigenstates. -/
theorem mapsEigenstates_of_permutation {f : State → State} {a : State} {s : Nat.Primes → Nat.Primes} (h : ∀ θ p, f θ p = a p + θ (s p)) :
    MapsEigenstates f := by
  intro n
  induction n using Nat.recOnMul with
  | zero => exact fun h0 => absurd rfl h0
  | one => exact fun _ => ⟨1, one_ne_zero, 1, fun θ => by rw [level_one, one_mul]; rfl⟩
  | prime p hp =>
    obtain ⟨P, rfl⟩ : ∃ P : Nat.Primes, (P : ℕ) = p := ⟨⟨p, hp⟩, rfl⟩
    exact fun _ => ⟨(s P : ℕ), (s P).2.ne_zero, fourier 1 (a P), fun θ => by
      rw [Record.level_prime, Record.level_prime, h, fourier_add_point]⟩
  | mul m n hm hn =>
    intro hmn
    have hm0 : m ≠ 0 := left_ne_zero_of_mul hmn
    have hn0 : n ≠ 0 := right_ne_zero_of_mul hmn
    obtain ⟨m', hm', c, hc⟩ := hm hm0
    obtain ⟨n', hn', d, hd⟩ := hn hn0
    refine ⟨m' * n', mul_ne_zero hm' hn', c * d, fun θ => ?_⟩
    rw [level_mul hm0 hn0, hc, hd, level_mul hm' hn']
    ring

/-- **THEOREM (and those are all).** A change that is undone by another maps eigenstates to eigenstates both ways exactly when it permutes the prime
modes, and phase-shifts each mode by a fixed amount. -/
theorem mapsEigenstates_iff {f g : State → State} (hfg : ∀ θ, f (g θ) = θ) (hgf : ∀ θ, g (f θ) = θ) :
    (MapsEigenstates f ∧ MapsEigenstates g) ↔ ∃ σ : Equiv.Perm Nat.Primes, ∀ (θ : State) (p : Nat.Primes), f θ p = f 0 p + θ (σ p) := by
  refine ⟨fun h => permutes_modes hfg hgf h.1 h.2, fun ⟨σ, h⟩ => ⟨mapsEigenstates_of_permutation (a := f 0) (s := σ) h, ?_⟩⟩
  refine mapsEigenstates_of_permutation (a := fun p => -f 0 (σ.symm p)) (s := σ.symm) fun θ p => ?_
  show g θ p = -f 0 (σ.symm p) + θ (σ.symm p)
  have h1 := h (g θ) (σ.symm p)
  rw [hfg, σ.apply_symm_apply] at h1
  rw [h1, neg_add_cancel_left]

/-! ## No such change moves one mode by the phase of another -/

/-- A phase shift by `π` is not zero. -/
theorem half_ne_zero : ((Real.pi : ℝ) : ModePhase) ≠ 0 := fun h => by
  have h1 := half_turn
  rw [h, fourier_eval_zero] at h1
  norm_num at h1

/-- **A change that phase-shifts one mode back by the phase of another does not map eigenstates to eigenstates both ways.** -/
theorem not_both_of_shifted_back {f g : State → State} (hfg : ∀ θ, f (g θ) = θ) (hgf : ∀ θ, g (f θ) = θ) {p q r : Nat.Primes}
    (hqr : q ≠ r) (h : ∀ θ : State, g θ p = -θ q + θ r) : ¬(MapsEigenstates f ∧ MapsEigenstates g) := fun ⟨hf, hg⟩ => by
  classical
  obtain ⟨σ, hσ⟩ := permutes_modes hgf hfg hg hf
  have key : ∀ θ : State, -θ q + θ r = θ (σ p) := fun θ => by
    have h1 := hσ θ p
    rw [h θ, h 0] at h1
    simp only [Pi.zero_apply, neg_zero, zero_add] at h1
    exact h1
  by_cases hs : σ p = r
  · have h1 := key (update 0 q ((Real.pi : ℝ) : ModePhase))
    rw [hs, update_self, update_of_ne hqr.symm, Pi.zero_apply, add_zero, neg_eq_zero] at h1
    exact half_ne_zero h1
  · have h1 := key (update 0 r ((Real.pi : ℝ) : ModePhase))
    rw [update_self, update_of_ne hqr, update_of_ne hs, Pi.zero_apply, Pi.zero_apply, neg_zero, zero_add] at h1
    exact half_ne_zero h1

/-- **The recording step of `LineShift` does not map eigenstates to eigenstates both ways.** -/
theorem recordShift_not_both (e : ℤ ↪ Nat.Primes) {d : ℕ} (q : Fin d → Nat.Primes) (hq : ∀ X, q X ∉ Set.range e) (hqi : Injective q)
    (X : Fin d) : ¬(MapsEigenstates (recordShift e q hq) ∧ MapsEigenstates (recordShift e q hq).symm) :=
  not_both_of_shifted_back (recordShift e q hq).apply_symm_apply (recordShift e q hq).symm_apply_apply (p := q X) (q := e (-1)) (r := q X)
    (fun h => hq X ⟨-1, h⟩) fun θ => recordShift_symm_record e q hq hqi θ X

/-- **Nor does the recording step of `RecordShift`.** -/
theorem freshRecordShift_not_both (e h : ℤ ↪ Nat.Primes) (he : ∀ j k, h j ≠ e k) :
    ¬(MapsEigenstates (RecordShift.freshRecordShift e h he) ∧ MapsEigenstates (RecordShift.freshRecordShift e h he).symm) :=
  not_both_of_shifted_back (RecordShift.freshRecordShift e h he).apply_symm_apply (RecordShift.freshRecordShift e h he).symm_apply_apply (p := h 0) (q := e (-1))
    (r := h (-1)) (he (-1) (-1)).symm fun θ => RecordShift.freshRecordShift_symm_place e h he θ

/-! ## The recording step maps eigenstates to eigenstates one way -/

/-- It is enough to look at the primes. -/
theorem mapsEigenstates_of_primes {f : State → State}
    (h : ∀ p : Nat.Primes, ∃ m : ℕ, m ≠ 0 ∧ ∃ c : ℂ, ∀ θ, level (p : ℕ) (f θ) = c * level m θ) : MapsEigenstates f := by
  intro n
  induction n using Nat.recOnMul with
  | zero => exact fun h0 => absurd rfl h0
  | one => exact fun _ => ⟨1, one_ne_zero, 1, fun θ => by rw [level_one, one_mul]; rfl⟩
  | prime p hp => exact fun _ => h ⟨p, hp⟩
  | mul m n hm hn =>
    intro hmn
    have hm0 : m ≠ 0 := left_ne_zero_of_mul hmn
    have hn0 : n ≠ 0 := right_ne_zero_of_mul hmn
    obtain ⟨m', hm', c, hc⟩ := hm hm0
    obtain ⟨n', hn', d, hd⟩ := hn hn0
    refine ⟨m' * n', mul_ne_zero hm' hn', c * d, fun θ => ?_⟩
    rw [level_mul hm0 hn0, hc, hd, level_mul hm' hn']
    ring

theorem MapsEigenstates.comp {f g : State → State} (hf : MapsEigenstates f) (hg : MapsEigenstates g) : MapsEigenstates (f ∘ g) := fun n hn => by
  obtain ⟨m, hm, c, hc⟩ := hf n hn
  obtain ⟨l, hl, d, hd⟩ := hg m hm
  exact ⟨l, hl, c * d, fun θ => by rw [comp_apply, hc, hd, mul_assoc]⟩

theorem lineShift_mapsEigenstates (e : ℤ ↪ Nat.Primes) : MapsEigenstates (lineShift e) :=
  mapsEigenstates_of_permutation (a := 0) (s := nextMode e) fun θ p => by
    rw [Pi.zero_apply, zero_add]
    rfl

/-- Recording takes the level of a record mode to the level of the mode and the record mode together. -/
theorem cwrite_mapsEigenstates {d : ℕ} (p q : Fin d → Nat.Primes) (hqi : Injective q) : MapsEigenstates (Record.cwrite p q) :=
  mapsEigenstates_of_primes fun r => by
    by_cases hr : r ∈ Set.range q
    · obtain ⟨X, rfl⟩ := hr
      refine ⟨(p X : ℕ) * (q X : ℕ), mul_ne_zero (p X).2.ne_zero (q X).2.ne_zero, 1, fun θ => ?_⟩
      rw [one_mul, level_mul (p X).2.ne_zero (q X).2.ne_zero, Record.level_prime, Record.level_prime, Record.level_prime, Record.cwrite,
        Pi.add_apply, hqi.extend_apply, fourier_add_point]
    · refine ⟨r, r.2.ne_zero, 1, fun θ => ?_⟩
      rw [one_mul, Record.level_prime, Record.level_prime, Record.cwrite, Pi.add_apply, extend_apply' _ _ _ hr, Pi.zero_apply, zero_add]

theorem recordShift_mapsEigenstates (e : ℤ ↪ Nat.Primes) {d : ℕ} (q : Fin d → Nat.Primes) (hq : ∀ X, q X ∉ Set.range e) (hqi : Injective q) :
    MapsEigenstates (recordShift e q hq) := (lineShift_mapsEigenstates e).comp (cwrite_mapsEigenstates (fun _ => e 0) q hqi)

/-- **The inverse of the recording step of `LineShift` does not map eigenstates to eigenstates.** -/
theorem recordShift_symm_not (e : ℤ ↪ Nat.Primes) {d : ℕ} (q : Fin d → Nat.Primes) (hq : ∀ X, q X ∉ Set.range e) (hqi : Injective q)
    (X : Fin d) : ¬MapsEigenstates (recordShift e q hq).symm := fun h => recordShift_not_both e q hq hqi X ⟨recordShift_mapsEigenstates e q hq hqi, h⟩

theorem freshRecordShift_mapsEigenstates (e h : ℤ ↪ Nat.Primes) (he : ∀ j k, h j ≠ e k) : MapsEigenstates (RecordShift.freshRecordShift e h he) :=
  (lineShift_mapsEigenstates h).comp (recordShift_mapsEigenstates e (fun _ : Fin 1 => h 0) (fun _ => RecordShift.record_off e he 0) fun _ _ _ => Subsingleton.elim _ _)

/-- **Nor does the inverse of the recording step of `RecordShift`.** -/
theorem freshRecordShift_symm_not (e h : ℤ ↪ Nat.Primes) (he : ∀ j k, h j ≠ e k) : ¬MapsEigenstates (RecordShift.freshRecordShift e h he).symm := fun hs =>
  freshRecordShift_not_both e h he ⟨freshRecordShift_mapsEigenstates e h he, hs⟩

/-! ## Which locks map eigenstates to eigenstates -/

/-- Whole numbers whose levels agree at every phase shift are the same. -/
theorem eq_of_same_phase {a b : ℤ} (h : ∀ x : ModePhase, a • x = b • x) : a = b := by
  by_contra hne
  have hz : ((a - b : ℤ) : ℝ) ≠ 0 := by exact_mod_cast sub_ne_zero.2 hne
  have h1 : (a - b) • ((Real.pi / ((a - b : ℤ) : ℝ) : ℝ) : ModePhase) = 0 := by rw [sub_smul, h, sub_self]
  have e : (a - b) • (Real.pi / ((a - b : ℤ) : ℝ)) = Real.pi := by
    rw [zsmul_eq_mul]
    field_simp
  rw [← AddCircle.coe_zsmul, e] at h1
  exact half_ne_zero h1

/-- The value of a relation when one mode alone is phase-shifted. -/
theorem relPhase_one_mode (k : Hysteresis.Relation) (s : Nat.Primes) (x : ModePhase) :
    Hysteresis.relPhase (Pi.single s x : State) k = k s • x := by
  rw [Hysteresis.relPhase_eq, Finset.sum_eq_single s]
  · rw [Pi.single_eq_same]
  · intro p _ hp
    rw [Pi.single_eq_of_ne hp, smul_zero]
  · intro hs
    rw [Finsupp.notMem_support_iff.1 hs, zero_smul]

/-- **THEOREM (a lock maps eigenstates to eigenstates exactly when it is a transposition of two modes).** -/
theorem lock_mapsEigenstates_iff (L : Hysteresis.Lock) : MapsEigenstates L.act ↔ L.k = Finsupp.single L.q 1 := by
  constructor
  · intro h
    obtain ⟨σ, hσ⟩ := permutes_modes L.act_act L.act_act h h
    have key : ∀ θ : State, Hysteresis.relPhase θ L.k = θ (σ L.r) := fun θ => by
      have h1 := hσ θ L.r
      have h0 : L.act 0 L.r = 0 := by
        rw [L.holds, Hysteresis.relPhase_eq]
        exact Finset.sum_eq_zero fun p _ => smul_zero _
      rwa [L.holds, h0, zero_add] at h1
    have hk : ∀ s, L.k s = if σ L.r = s then 1 else 0 := fun s => eq_of_same_phase fun x => by
      rw [← relPhase_one_mode, key]
      split_ifs with hs
      · rw [hs, Pi.single_eq_same, one_smul]
      · rw [Pi.single_eq_of_ne hs, zero_smul]
    have hq : σ L.r = L.q := by
      by_contra hne
      have h1 := hk L.q
      rw [L.moves, ite_eq_right hne] at h1
      exact one_ne_zero h1
    ext s
    rw [hk s, hq, Finsupp.single_apply]
  · intro hk
    refine mapsEigenstates_of_permutation (a := 0) (s := Equiv.swap L.q L.r) fun θ p => ?_
    have ht : Hysteresis.relPhase θ L.k = θ L.q := by rw [hk, Hysteresis.relPhase_single, one_smul]
    rw [Pi.zero_apply, zero_add]
    by_cases hp : p = L.q
    · rw [hp, Equiv.swap_apply_left, L.act_q, Hysteresis.Lock.off, ht, sub_sub_cancel]
    · by_cases hr : p = L.r
      · rw [hr, Equiv.swap_apply_right, L.holds, ht]
      · rw [Equiv.swap_apply_of_ne_of_ne hp hr, L.act_other hp hr]

/-! ## Permuting the modes -/

/-- **The permutation of the modes** as a change of the states: each mode takes the phase of the mode that the permutation sends it to. -/
def permuteModes (σ : Equiv.Perm Nat.Primes) : State ≃ₜ+ State where
  toFun θ := fun p => θ (σ p)
  invFun θ := fun p => θ (σ.symm p)
  left_inv θ := funext fun p => congrArg θ (σ.apply_symm_apply p)
  right_inv θ := funext fun p => congrArg θ (σ.symm_apply_apply p)
  map_add' _ _ := rfl
  continuous_toFun := continuous_pi fun _ => continuous_apply _
  continuous_invFun := continuous_pi fun _ => continuous_apply _

theorem permuteModes_apply (σ : Equiv.Perm Nat.Primes) (θ : State) (p : Nat.Primes) : permuteModes σ θ p = θ (σ p) := rfl

theorem permuteModes_symm_apply (σ : Equiv.Perm Nat.Primes) (θ : State) (p : Nat.Primes) : (permuteModes σ).symm θ p = θ (σ.symm p) := rfl

/-- **Every such change is of this kind**: a permutation of the modes and a phase shift of each. -/
theorem is_step {f g : State → State} (hfg : ∀ θ, f (g θ) = θ) (hgf : ∀ θ, g (f θ) = θ) (hf : MapsEigenstates f) (hg : MapsEigenstates g) :
    ∃ (σ : Equiv.Perm Nat.Primes) (u : State), ∀ θ, g θ = (permuteModes σ).symm (u + θ) := by
  obtain ⟨τ, hτ⟩ := permutes_modes hgf hfg hg hf
  refine ⟨τ.symm, fun r => g 0 (τ.symm r), fun θ => funext fun p => ?_⟩
  show g θ p = g 0 (τ.symm (τ p)) + θ (τ p)
  rw [τ.symm_apply_apply, hτ]

/-- The step with a phase shift, for a permutation of the modes, is the wave composed with that change of the states. -/
theorem evolvedShifted_eq (σ : Equiv.Perm Nat.Primes) (u : State) (ψ : Amp) :
    evolvedShifted (permuteModes σ) u ψ = koopman (fun θ : State => (permuteModes σ).symm (u + θ))
      ((keeps (permuteModes σ).symm).comp (measurePreserving_add_left haar u)) ψ := by
  show koopman (u + ·) (measurePreserving_add_left haar u) (koopman (permuteModes σ).symm (keeps (permuteModes σ).symm) ψ) = _
  rw [koopman_koopman]
  rfl

/-! ## An infinite orbit is a line that is shifted -/

theorem zpow_ne_of_infinite_orbit {σ : Equiv.Perm Nat.Primes} {p : Nat.Primes} (h : ∀ n : ℕ, n ≠ 0 → (σ ^ n) p ≠ p) {k : ℤ} (hk : k ≠ 0) :
    (σ ^ k) p ≠ p := fun hp => by
  by_cases hneg : k < 0
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -k by omega)
    refine h n (by omega) ?_
    rw [← zpow_natCast, ← hn, zpow_neg, Equiv.Perm.inv_eq_iff_eq]
    exact hp.symm
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ k by omega)
    refine h n (by omega) ?_
    rw [← zpow_natCast, ← hn]
    exact hp

/-- **The line a mode makes when its orbit is infinite**: the modes it passes through, in order. -/
def orbitLine (σ : Equiv.Perm Nat.Primes) (p : Nat.Primes) (h : ∀ n : ℕ, n ≠ 0 → (σ ^ n) p ≠ p) : ℤ ↪ Nat.Primes where
  toFun k := (σ ^ k) p
  inj' j k hjk := by
    by_contra hne
    have h1 : (σ ^ (-k + j)) p = p := by
      rw [zpow_add, Equiv.Perm.mul_apply, zpow_neg, Equiv.Perm.inv_eq_iff_eq]
      exact hjk
    exact zpow_ne_of_infinite_orbit h (by omega : -k + j ≠ 0) h1

/-- **THEOREM (that line is shifted).** -/
theorem shiftsLine_permuteModes (σ : Equiv.Perm Nat.Primes) (p : Nat.Primes) (h : ∀ n : ℕ, n ≠ 0 → (σ ^ n) p ≠ p) :
    ShiftsLine (orbitLine σ p h) (permuteModes σ) where
  line θ k := by
    show θ (σ ((σ ^ k) p)) = θ ((σ ^ (k + 1)) p)
    rw [show k + 1 = 1 + k from add_comm k 1, zpow_one_add, Equiv.Perm.mul_apply]
  rest u hu r hr := by
    show u (σ r) = 0
    refine hu _ fun ⟨j, _, hj⟩ => hr ⟨j - 1, ?_⟩
    show (σ ^ (j - 1)) p = r
    rw [show j - 1 = -1 + j by ring, zpow_add, Equiv.Perm.mul_apply, zpow_neg_one, Equiv.Perm.inv_eq_iff_eq]
    exact hj

/-! ## When every orbit is finite -/

/-- The continuous changes of the whole that preserve its measure. -/
abbrev Keeping : Type := {g : C(State, State) // MeasurePreserving g haar haar}

/-- **A wave composed with a change that moves every state only a little is changed only a little.** -/
theorem koopman_near (ψ : Amp) {ε : ℝ} (hε : 0 < ε) :
    ∃ W ∈ 𝓝 (0 : State), ∀ (g : State → State) (_ : Continuous g) (hg : MeasurePreserving g haar haar),
      (∀ θ, g θ - θ ∈ W) → ‖koopman g hg ψ - ψ‖ < ε := by
  have : haar.Regular := by unfold haar; infer_instance
  have hcont : Continuous fun g : Keeping => Lp.compMeasurePreserving g.1 g.2 ψ :=
    (Lp.compMeasurePreserving_continuous haar haar ℂ (p := 2) ENNReal.ofNat_ne_top).comp (continuous_const.prodMk continuous_id)
  have hid : MeasurePreserving (⇑(ContinuousMap.id State)) haar haar := MeasurePreserving.id haar
  have e0 : Lp.compMeasurePreserving (⇑(ContinuousMap.id State)) hid ψ = ψ := Lp.compMeasurePreserving_id_apply ψ
  have hmem : (fun g : Keeping => Lp.compMeasurePreserving g.1 g.2 ψ) ⁻¹' Metric.ball ψ ε ∈
      𝓝 (⟨ContinuousMap.id State, hid⟩ : Keeping) :=
    hcont.continuousAt.preimage_mem_nhds (by
      show Metric.ball ψ ε ∈ 𝓝 (Lp.compMeasurePreserving (⇑(ContinuousMap.id State)) hid ψ)
      rw [e0]
      exact Metric.ball_mem_nhds ψ hε)
  rw [nhds_subtype_eq_comap] at hmem
  obtain ⟨U, hU, hUs⟩ := Filter.mem_comap.1 hmem
  rw [nhds_eq_comap_uniformity] at hU
  obtain ⟨V, hV, hVU⟩ :=
    (ContinuousMap.hasBasis_compactConvergenceUniformity_of_compact.comap (Prod.mk (ContinuousMap.id State))).mem_iff.1 hU
  rw [uniformity_eq_comap_nhds_zero State] at hV
  obtain ⟨W, hW, hWV⟩ := Filter.mem_comap.1 hV
  refine ⟨W, hW, fun g hc hg h => ?_⟩
  have h1 : (⟨⟨g, hc⟩, hg⟩ : Keeping) ∈ (fun g : Keeping => Lp.compMeasurePreserving g.1 g.2 ψ) ⁻¹' Metric.ball ψ ε :=
    hUs (hVU fun θ => hWV (h θ))
  have h2 : dist (koopman g hg ψ) ψ < ε := h1
  rw [dist_eq_norm] at h2
  exact h2

/-- **The multiples of a phase shift come back**: as near to zero as we like, after any number of steps. -/
theorem nsmul_returns (b : State) {W : Set State} (hW : W ∈ 𝓝 (0 : State)) (L : ℕ) : ∃ k : ℕ, L < k ∧ k • b ∈ W := by
  obtain ⟨c, hc⟩ : ∃ c, MapClusterPt c atTop fun k : ℕ => k • b := exists_clusterPt_of_compactSpace _
  have hsub : Tendsto (fun x : State × State => x.2 - x.1) (𝓝 (c, c)) (𝓝 0) := by
    have h : Tendsto (fun x : State × State => x.2 - x.1) (𝓝 (c, c)) (𝓝 (c - c)) :=
      (continuous_snd.sub continuous_fst : Continuous fun x : State × State => x.2 - x.1).tendsto (c, c)
    rwa [sub_self] at h
  have hpre : (fun x : State × State => x.2 - x.1) ⁻¹' W ∈ 𝓝 (c, c) := hsub hW
  obtain ⟨N₁, hN₁, N₂, hN₂, hN⟩ := mem_nhds_prod_iff.1 hpre
  have hfreq : ∃ᶠ k : ℕ in atTop, k • b ∈ N₁ ∩ N₂ := hc.frequently (p := fun y => y ∈ N₁ ∩ N₂) (inter_mem hN₁ hN₂)
  obtain ⟨k₁, -, hk₁⟩ := hfreq.forall_exists_of_atTop 0
  obtain ⟨k₂, hk₂, hk₂'⟩ := hfreq.forall_exists_of_atTop (k₁ + L + 1)
  refine ⟨k₂ - k₁, by omega, ?_⟩
  have h1 : (k₂ - k₁) • b + k₁ • b = k₂ • b := by rw [← add_nsmul, Nat.sub_add_cancel (by omega)]
  rw [eq_sub_of_add_eq h1]
  exact hN (Set.mk_mem_prod hk₁.1 hk₂'.2)

/-- Steps of a change that permutes the modes and phase-shifts them: the phase shifts add up, and the modes are moved again. -/
theorem iterate_modes {G : State → State} {a : State} {s : Nat.Primes → Nat.Primes} (h : ∀ θ r, G θ r = a r + θ (s r)) (n : ℕ)
    (θ : State) (r : Nat.Primes) : G^[n] θ r = G^[n] 0 r + θ (s^[n] r) := by
  induction n generalizing r with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply' G n θ, iterate_succ_apply' G n 0, iterate_succ_apply s n r, h (G^[n] θ) r, h (G^[n] 0) r, ih (s r),
      add_assoc]

/-- Where a mode comes back after `N` steps, `N k` steps shift its phase `k` times as far. -/
theorem iterate_period {G : State → State} {a : State} {s : Nat.Primes → Nat.Primes} (h : ∀ θ r, G θ r = a r + θ (s r)) {N : ℕ}
    {r : Nat.Primes} (hr : s^[N] r = r) (k : ℕ) (θ : State) : G^[N * k] θ r = k • G^[N] 0 r + θ r := by
  induction k generalizing θ with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, iterate_add_apply, ih, iterate_modes h N θ r, hr, succ_nsmul, add_assoc]

/-- Finitely many modes with finite orbits have a common period. -/
theorem common_period {s : Nat.Primes → Nat.Primes} (hs : ∀ r, ∃ n : ℕ, n ≠ 0 ∧ s^[n] r = r) (F : Finset Nat.Primes) :
    ∃ N : ℕ, N ≠ 0 ∧ ∀ r ∈ F, s^[N] r = r := by
  choose n hn hp using hs
  refine ⟨∏ r ∈ F, n r, Finset.prod_ne_zero_iff.2 fun r _ => hn r, fun r hr => ?_⟩
  obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem n hr
  rw [hc]
  exact (show IsPeriodicPt s (n r) r from hp r).mul_const c

/-- **THEOREM (when every orbit is finite, every wave is recurrent)**: as near to itself as we like, after any number of steps. -/
theorem recurrent (σ : Equiv.Perm Nat.Primes) (u : State) (hσ : ∀ p, ∃ n : ℕ, n ≠ 0 ∧ (σ ^ n) p = p) (ψ : Amp) {ε : ℝ} (hε : 0 < ε)
    (L : ℕ) : ∃ s : ℕ, ‖(evolvedShifted (permuteModes σ) u ^ (s + L)) ψ - ψ‖ < ε := by
  have hGm : MeasurePreserving (fun θ : State => (permuteModes σ).symm (u + θ)) haar haar :=
    (keeps (permuteModes σ).symm).comp (measurePreserving_add_left haar u)
  have hGc : Continuous fun θ : State => (permuteModes σ).symm (u + θ) :=
    (permuteModes σ).symm.continuous.comp (continuous_const.add continuous_id)
  have hG : ∀ (θ : State) (r : Nat.Primes),
      (fun θ : State => (permuteModes σ).symm (u + θ)) θ r = (fun r => u (σ.symm r)) r + θ (σ.symm r) := fun _ _ => rfl
  have hstep : evolvedShifted (permuteModes σ) u = koopman (fun θ : State => (permuteModes σ).symm (u + θ)) hGm :=
    LinearIsometry.ext fun φ => evolvedShifted_eq σ u φ
  have hs : ∀ r, ∃ n : ℕ, n ≠ 0 ∧ (⇑σ.symm)^[n] r = r := fun r => by
    obtain ⟨n, hn, h⟩ := hσ r
    refine ⟨n, hn, ?_⟩
    rw [Equiv.Perm.iterate_eq_pow, ← Equiv.Perm.inv_def, inv_pow, Equiv.Perm.inv_eq_iff_eq, h]
  obtain ⟨W, hW, hnear⟩ := koopman_near ψ hε
  rw [nhds_pi, Filter.mem_pi'] at hW
  obtain ⟨F, t, ht, hsub⟩ := hW
  obtain ⟨N, hN, hper⟩ := common_period hs F
  obtain ⟨k, hk, hkb⟩ := nsmul_returns ((fun θ : State => (permuteModes σ).symm (u + θ))^[N] 0)
    (set_pi_mem_nhds F.finite_toSet fun r _ => ht r) L
  have hLk : L ≤ N * k := (Nat.le_of_lt hk).trans (Nat.le_mul_of_pos_left k (Nat.pos_of_ne_zero hN))
  refine ⟨N * k - L, ?_⟩
  rw [Nat.sub_add_cancel hLk, hstep, koopman_pow]
  refine hnear _ (hGc.iterate _) _ fun θ => hsub fun r hr => ?_
  show (fun θ : State => (permuteModes σ).symm (u + θ))^[N * k] θ r - θ r ∈ t r
  rw [iterate_period (G := fun θ : State => (permuteModes σ).symm (u + θ)) (a := fun r => u (σ.symm r)) (s := ⇑σ.symm) hG (hper r hr),
    add_sub_cancel_right]
  exact hkb r hr

/-- **THEOREM (so nothing leaves a view that has autonomous dynamics).** -/
theorem all_recurrent_not_dissipative (σ : Equiv.Perm Nat.Primes) (u : State) (hσ : ∀ p, ∃ n : ℕ, n ≠ 0 ∧ (σ ^ n) p = p) (H : Submodule ℂ Amp)
    [H.HasOrthogonalProjection] (h : Autonomous (fun n : ℕ => evolvedShifted (permuteModes σ) u ^ n) H) {ψ : Amp} (hψ : ψ ∈ H) (n : ℕ) :
    (evolvedShifted (permuteModes σ) u ^ n) ψ ∈ H :=
  AutonomousView.recurrent_not_dissipative _ H h hψ (fun _ hε a => recurrent σ u hσ ψ hε a) n

/-! ## Exactly when -/

/-- **THEOREM (irreversible dynamics, exactly when some mode has an infinite orbit).** Take a change that permutes the modes and phase-shifts each:
by `permutes_modes` and `is_step` those are all the changes that can be undone and map eigenstates to eigenstates. It gives some view autonomous
dynamics that lose norm, exactly when some mode has an infinite orbit. -/
theorem irreversible_iff (σ : Equiv.Perm Nat.Primes) (u : State) :
    (∃ (H : Submodule ℂ Amp) (_ : H.HasOrthogonalProjection), Autonomous (fun n : ℕ => evolvedShifted (permuteModes σ) u ^ n) H ∧
        ∃ ψ ∈ H, ∃ n : ℕ, (evolvedShifted (permuteModes σ) u ^ n) ψ ∉ H) ↔
      ∃ p : Nat.Primes, ∀ n : ℕ, n ≠ 0 → (σ ^ n) p ≠ p := by
  constructor
  · rintro ⟨H, _, h, ψ, hψ, n, hn⟩
    by_contra hall
    have hback : ∀ p, ∃ n : ℕ, n ≠ 0 ∧ (σ ^ n) p = p := fun p => by
      by_contra hp
      exact hall ⟨p, fun n hn h => hp ⟨n, hn, h⟩⟩
    exact hn (all_recurrent_not_dissipative σ u hback H h hψ n)
  · rintro ⟨p, hp⟩
    refine ⟨view (orbitLine σ p hp), inferInstance, view_autonomous_shifted (shiftsLine_permuteModes σ p hp) u, quantum (orbitLine σ p hp) 0,
      quantum_view _ le_rfl, 1, ?_⟩
    rw [pow_one]
    exact leaves_shifted (shiftsLine_permuteModes σ p hp) u

/-! ## The same inside the forward whole -/

/-- **A change that maps eigenstates to eigenstates keeps the forward whole.** -/
theorem koopman_forward {f : State → State} (hm : MeasurePreserving f haar haar) (h : MapsEigenstates f) {F : Amp} (hF : F ∈ forward) :
    koopman f hm F ∈ forward := by
  have hle : forward ≤ forward.comap (koopman f hm).toLinearMap := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 ?_)
      ((Submodule.isClosed_topologicalClosure _).preimage (koopman f hm).continuous)
    rintro _ ⟨n, hn, rfl⟩
    obtain ⟨m, hm0, c, hc⟩ := h n hn
    have e : koopman f hm (lev n) = c • lev m := by
      rw [lev, lev, koopman_toLp, ← MemLp.toLp_const_smul]
      exact MemLp.toLp_congr _ _ (.of_forall hc)
    change koopman f hm (lev n) ∈ forward
    rw [e]
    exact forward.smul_mem _ (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨m, hm0, rfl⟩))
  exact hle hF

theorem permuteModes_mapsEigenstates (σ : Equiv.Perm Nat.Primes) : MapsEigenstates (permuteModes σ) :=
  mapsEigenstates_of_permutation (a := 0) (s := σ) fun θ p => by rw [Pi.zero_apply, zero_add, permuteModes_apply]

theorem permuteModes_symm_mapsEigenstates (σ : Equiv.Perm Nat.Primes) : MapsEigenstates (permuteModes σ).symm :=
  mapsEigenstates_of_permutation (a := 0) (s := σ.symm) fun θ p => by rw [Pi.zero_apply, zero_add, permuteModes_symm_apply]

/-- **The step keeps the forward whole**, and so does the step taken back. -/
theorem evolvedShifted_forward (σ : Equiv.Perm Nat.Primes) (u : State) {F : Amp} (hF : F ∈ forward) : evolvedShifted (permuteModes σ) u F ∈ forward :=
  phaseShift_forward u (koopman_forward (keeps (permuteModes σ).symm) (permuteModes_symm_mapsEigenstates σ) hF)

theorem evolvedShiftedBack_forward (σ : Equiv.Perm Nat.Primes) (u : State) {F : Amp} (hF : F ∈ forward) : evolvedShiftedBack (permuteModes σ) u F ∈ forward :=
  koopman_forward (keeps (permuteModes σ)) (permuteModes_mapsEigenstates σ) (phaseShift_forward (-u) hF)

/-- **The view inside the forward whole**: its waves that do not depend on the modes that have passed. -/
def forwardView (e : ℤ ↪ Nat.Primes) : Submodule ℂ Amp := view e ⊓ forward

instance (e : ℤ ↪ Nat.Primes) : (forwardView e).HasOrthogonalProjection := by
  have hc : IsClosed (forwardView e : Set Amp) := (isClosed_apart (passed e)).inter (Submodule.isClosed_topologicalClosure _)
  have : CompleteSpace (forwardView e) := IsClosed.completeSpace_coe (hs := hc)
  infer_instance

/-- That view has autonomous dynamics too. -/
theorem forwardView_autonomous {e : ℤ ↪ Nat.Primes} {σ : Equiv.Perm Nat.Primes} (hf : ShiftsLine e (permuteModes σ)) (u : State) :
    Autonomous (fun n : ℕ => evolvedShifted (permuteModes σ) u ^ n) (forwardView e) := by
  refine AutonomousView.autonomous_of_backwards_invariant (fun n : ℕ => evolvedShifted (permuteModes σ) u ^ n) (forwardView e) (fun x => ?_)
    (fun s t x => evolvedShifted_add (permuteModes σ) u s t x) (V := fun n : ℕ => evolvedShiftedBack (permuteModes σ) u ^ n) (fun n x => ?_) (fun n x hx => ?_)
  · show (evolvedShifted (permuteModes σ) u ^ 0) x = x
    rw [pow_zero]
    rfl
  · show (evolvedShiftedBack (permuteModes σ) u ^ n) ((evolvedShifted (permuteModes σ) u ^ n) x) = x
    rw [LinearIsometry.coe_pow, LinearIsometry.coe_pow]
    exact LeftInverse.iterate (evolvedShiftedBack_evolvedShifted (permuteModes σ) u) n x
  · show (evolvedShiftedBack (permuteModes σ) u ^ n) x ∈ forwardView e
    rw [LinearIsometry.coe_pow]
    exact Set.MapsTo.iterate (s := (forwardView e : Set Amp))
      (fun y hy => ⟨backwards_invariant_shifted hf u hy.1, evolvedShiftedBack_forward σ u hy.2⟩) n hx

/-- **THEOREM (irreversible dynamics with energy never negative, exactly when some mode has an infinite orbit).** -/
theorem irreversible_forward_iff (σ : Equiv.Perm Nat.Primes) (u : State) :
    (∃ (H : Submodule ℂ Amp) (_ : H.HasOrthogonalProjection), H ≤ forward ∧ Autonomous (fun n : ℕ => evolvedShifted (permuteModes σ) u ^ n) H ∧
        ∃ ψ ∈ H, ∃ n : ℕ, (evolvedShifted (permuteModes σ) u ^ n) ψ ∉ H) ↔
      ∃ p : Nat.Primes, ∀ n : ℕ, n ≠ 0 → (σ ^ n) p ≠ p := by
  constructor
  · rintro ⟨H, i, _, h⟩
    exact (irreversible_iff σ u).1 ⟨H, i, h⟩
  · rintro ⟨p, hp⟩
    have hq : quantum (orbitLine σ p hp) 0 ∈ forward :=
      Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨_, (orbitLine σ p hp 0).2.ne_zero, rfl⟩)
    refine ⟨forwardView (orbitLine σ p hp), inferInstance, inf_le_right, forwardView_autonomous (shiftsLine_permuteModes σ p hp) u,
      quantum (orbitLine σ p hp) 0, ⟨quantum_view _ le_rfl, hq⟩, 1, fun h => ?_⟩
    rw [pow_one] at h
    exact leaves_shifted (shiftsLine_permuteModes σ p hp) u h.1

/-- **THEOREM (all together).** Let a change of the whole's states be undone by another, and let both map eigenstates to eigenstates. Then it
permutes the prime modes and phase-shifts each, waves can be composed with it, and it gives some view autonomous dynamics that lose norm exactly
when some mode has an infinite orbit. -/
theorem irreversible_change_iff {f g : State → State} (hfg : ∀ θ, f (g θ) = θ) (hgf : ∀ θ, g (f θ) = θ) (hf : MapsEigenstates f) (hg : MapsEigenstates g) :
    ∃ (σ : Equiv.Perm Nat.Primes) (hm : MeasurePreserving g haar haar), (∀ (θ : State) (p : Nat.Primes), f θ p = f 0 p + θ (σ p)) ∧
      ((∃ (H : Submodule ℂ Amp) (_ : H.HasOrthogonalProjection), Autonomous (fun n : ℕ => koopman g hm ^ n) H ∧
          ∃ ψ ∈ H, ∃ n : ℕ, (koopman g hm ^ n) ψ ∉ H) ↔ ∃ p : Nat.Primes, ∀ n : ℕ, n ≠ 0 → (σ ^ n) p ≠ p) := by
  obtain ⟨σ, hσ⟩ := permutes_modes hfg hgf hf hg
  have hg' : g = fun θ => (permuteModes σ).symm (-f 0 + θ) := funext fun θ => funext fun p => by
    show g θ p = -f 0 (σ.symm p) + θ (σ.symm p)
    have h1 := hσ (g θ) (σ.symm p)
    rw [hfg, σ.apply_symm_apply] at h1
    rw [h1, neg_add_cancel_left]
  subst hg'
  have hm : MeasurePreserving (fun θ : State => (permuteModes σ).symm (-f 0 + θ)) haar haar :=
    (keeps (permuteModes σ).symm).comp (measurePreserving_add_left haar (-f 0))
  have hstep : evolvedShifted (permuteModes σ) (-f 0) = koopman (fun θ : State => (permuteModes σ).symm (-f 0 + θ)) hm :=
    LinearIsometry.ext fun φ => evolvedShifted_eq σ (-f 0) φ
  refine ⟨σ, hm, hσ, ?_⟩
  rw [← hstep]
  exact irreversible_iff σ (-f 0)

end

end DimensionalUnification.EigenstateMaps

#print axioms DimensionalUnification.EigenstateMaps.level_unique
#print axioms DimensionalUnification.EigenstateMaps.keeps_products
#print axioms DimensionalUnification.EigenstateMaps.permutes_modes
#print axioms DimensionalUnification.EigenstateMaps.mapsEigenstates_iff
#print axioms DimensionalUnification.EigenstateMaps.is_step
#print axioms DimensionalUnification.EigenstateMaps.not_both_of_shifted_back
#print axioms DimensionalUnification.EigenstateMaps.recordShift_not_both
#print axioms DimensionalUnification.EigenstateMaps.freshRecordShift_not_both
#print axioms DimensionalUnification.EigenstateMaps.lock_mapsEigenstates_iff
#print axioms DimensionalUnification.EigenstateMaps.shiftsLine_permuteModes
#print axioms DimensionalUnification.EigenstateMaps.koopman_near
#print axioms DimensionalUnification.EigenstateMaps.nsmul_returns
#print axioms DimensionalUnification.EigenstateMaps.recurrent
#print axioms DimensionalUnification.EigenstateMaps.all_recurrent_not_dissipative
#print axioms DimensionalUnification.EigenstateMaps.irreversible_iff
#print axioms DimensionalUnification.EigenstateMaps.irreversible_change_iff
#print axioms DimensionalUnification.EigenstateMaps.irreversible_forward_iff
#print axioms DimensionalUnification.EigenstateMaps.evolvedShifted_forward
#print axioms DimensionalUnification.EigenstateMaps.recordShift_symm_not
#print axioms DimensionalUnification.EigenstateMaps.freshRecordShift_symm_not
