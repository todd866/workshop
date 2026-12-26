import DimensionalUnification.Hangs.MisalignedMatter

/-!
# Quantum second law under unitary coupling and dephasing

Connects the classical `SecondLaw` / `CrossSpaceProcess` floor to quantum density matrices,
von Neumann entropy, coherence loss, and finite-time dissipation:

1. **Purity drops under dephasing (`purity_strictly_drops_under_dephasing`):**
   for a qubit density matrix `[[p, c], [c, 1 - p]]`, any strict reduction in coherence magnitude
   strictly lowers `Tr(ρ²) = p² + (1 - p)² + 2 c²`.
2. **Dephasing strictly increases von Neumann entropy (`dephasing_strictly_increases_vonNeumann_entropy`):**
   using the exact eigenvalues `(1 ± √((2p - 1)² + 4c²)) / 2` and strict anti-monotonicity of binary
   entropy on `[1/2, 1]`, reducing `|c|` strictly raises `vnEnt2 p c`.
3. **Zero coherence recovers Shannon entropy (`zero_coherence_recovers_shannon`):**
   at `c = 0`, `vnEnt2 p 0 = binEnt p`.
4. **Quantum dephasing heat floor (`quantum_dephasing_heat_floor`):**
   from the Reeb-Wolf identity `ΔS_S + β Q_B = I(S':B') + D(ρ_B' ‖ ρ_B)` with nonnegative mutual
   information and relative entropy, `Q_B ≥ -ΔS_S / β`; restoring lost coherence from `c'` back to
   `c` (`c'² < c²`) therefore costs strictly positive heat `Q_B ≥ (vnEnt2 p c' - vnEnt2 p c) / β > 0`.
5. **Finite-time dissipation scales as `1 / τ` (`finite_time_dissipation_inv_tau`):**
   `protocolHeat Q_min κ τ = Q_min + κ / τ` exceeds `Q_min` for every finite `τ > 0`, decreases
   strictly with `τ`, and approaches `Q_min` arbitrarily closely as `τ → ∞`.

**What is taken.** Two-level Hermitian matrix parametrization and the Reeb-Wolf entropy balance
identity (verified numerically to machine precision across exact `4×4` partial-SWAP unitaries in
`rust/non3d-physics/src/quantum_second_law.rs`).

**What is not shown.** Microscopic derivation of the finite-time friction coefficient `κ` from the
prime-mode Hamiltonian.
-/

namespace DimensionalUnification.Hangs.QuantumSecondLaw

noncomputable section

/-- Binary entropy in nats: `-(x log x + (1 - x) log (1 - x))`. -/
def binEnt (x : ℝ) : ℝ := -(x * Real.log x + (1 - x) * Real.log (1 - x))

/-- Purity `Tr(ρ²)` of a real-coherence qubit density matrix `[[p, c], [c, 1 - p]]`. -/
def purity2 (p c : ℝ) : ℝ := p ^ 2 + (1 - p) ^ 2 + 2 * c ^ 2

/-- Upper eigenvalue of `[[p, c], [c, 1 - p]]`. -/
def lamPlus (p c : ℝ) : ℝ := (1 + Real.sqrt ((2 * p - 1) ^ 2 + 4 * c ^ 2)) / 2

/-- Lower eigenvalue of `[[p, c], [c, 1 - p]]`. -/
def lamMinus (p c : ℝ) : ℝ := (1 - Real.sqrt ((2 * p - 1) ^ 2 + 4 * c ^ 2)) / 2

/-- Von Neumann entropy of the qubit state `[[p, c], [c, 1 - p]]`. -/
def vnEnt2 (p c : ℝ) : ℝ := binEnt (lamPlus p c)

/-- Binary entropy is symmetric around `1/2`. -/
lemma binEnt_symm (x : ℝ) : binEnt (1 - x) = binEnt x := by
  unfold binEnt
  ring_nf

/-- Derivative of `binEnt` on `(0, 1)` is `log (1 - x) - log x`. -/
lemma hasDerivAt_binEnt {x : ℝ} (h0 : 0 < x) (h1 : x < 1) :
    HasDerivAt binEnt (Real.log (1 - x) - Real.log x) x := by
  have h1x : 0 < 1 - x := by linarith
  have hmul1 : HasDerivAt (fun t : ℝ => t * Real.log t) (1 * Real.log x + x * x⁻¹) x :=
    (hasDerivAt_id x).mul (Real.hasDerivAt_log h0.ne')
  have hsub : HasDerivAt (fun t : ℝ => 1 - t) (-1 : ℝ) x :=
    (((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).congr_deriv (by ring)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ => rfl)
  have hlog2 : HasDerivAt (fun t : ℝ => Real.log (1 - t)) ((1 - x)⁻¹ * (-1)) x :=
    (Real.hasDerivAt_log h1x.ne').comp x hsub
  have hmul2 : HasDerivAt (fun t : ℝ => (1 - t) * Real.log (1 - t))
      ((-1) * Real.log (1 - x) + (1 - x) * ((1 - x)⁻¹ * (-1))) x :=
    hsub.mul hlog2
  have hneg := (hmul1.add hmul2).neg
  have hval : -(1 * Real.log x + x * x⁻¹ + (-1 * Real.log (1 - x) + (1 - x) * ((1 - x)⁻¹ * (-1)))) =
      Real.log (1 - x) - Real.log x := by
    field_simp [h0.ne', h1x.ne']
    ring
  exact hneg.congr_deriv hval |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by simp [binEnt])

/-- `binEnt` is strictly decreasing on `[1/2, 1]`. -/
lemma strictAntiOn_binEnt : StrictAntiOn binEnt (Set.Icc (1 / 2 : ℝ) 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc (1 / 2 : ℝ) 1) ?_ ?_
  · have h1 : Continuous (fun x : ℝ => x * Real.log x) := Real.continuous_mul_log
    have h2 : Continuous (fun x : ℝ => (1 - x) * Real.log (1 - x)) :=
      h1.comp (continuous_const.sub continuous_id)
    exact (h1.add h2).neg.continuousOn
  · intro x hx
    rw [interior_Icc] at hx
    have h0 : 0 < x := by linarith [hx.1]
    have h1 : x < 1 := hx.2
    have h1x : 0 < 1 - x := by linarith
    have hd := hasDerivAt_binEnt h0 h1
    rw [hd.deriv]
    have hlt : 1 - x < x := by linarith [hx.1]
    have hlog : Real.log (1 - x) < Real.log x := Real.log_lt_log h1x hlt
    linarith

/-- **Purity strictly drops under any coherence reduction.** -/
theorem purity_strictly_drops_under_dephasing {p c c' : ℝ} (hc : c' ^ 2 < c ^ 2) :
    purity2 p c' < purity2 p c := by
  unfold purity2
  linarith

/-- **Dephasing strictly increases von Neumann entropy.** -/
theorem dephasing_strictly_increases_vonNeumann_entropy {p c c' : ℝ}
    (_hp0 : 0 ≤ p) (_hp1 : p ≤ 1) (hpsd : c ^ 2 ≤ p * (1 - p)) (hc : c' ^ 2 < c ^ 2) :
    vnEnt2 p c < vnEnt2 p c' := by
  unfold vnEnt2
  have hrad_nn' : 0 ≤ (2 * p - 1) ^ 2 + 4 * c' ^ 2 := by positivity
  have hrad_lt : (2 * p - 1) ^ 2 + 4 * c' ^ 2 < (2 * p - 1) ^ 2 + 4 * c ^ 2 := by linarith
  have hrad_le1 : (2 * p - 1) ^ 2 + 4 * c ^ 2 ≤ 1 := by nlinarith
  have hsq_lt : Real.sqrt ((2 * p - 1) ^ 2 + 4 * c' ^ 2) <
      Real.sqrt ((2 * p - 1) ^ 2 + 4 * c ^ 2) := Real.sqrt_lt_sqrt hrad_nn' hrad_lt
  have hsq_le1 : Real.sqrt ((2 * p - 1) ^ 2 + 4 * c ^ 2) ≤ 1 := by
    calc Real.sqrt ((2 * p - 1) ^ 2 + 4 * c ^ 2) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hrad_le1
      _ = 1 := Real.sqrt_one
  have hsq_nn' : 0 ≤ Real.sqrt ((2 * p - 1) ^ 2 + 4 * c' ^ 2) := Real.sqrt_nonneg _
  have hl'_mem : lamPlus p c' ∈ Set.Icc (1 / 2 : ℝ) 1 := by
    unfold lamPlus
    constructor <;> linarith
  have hl_mem : lamPlus p c ∈ Set.Icc (1 / 2 : ℝ) 1 := by
    unfold lamPlus
    constructor <;> linarith
  have hlam_lt : lamPlus p c' < lamPlus p c := by
    unfold lamPlus
    linarith
  exact strictAntiOn_binEnt hl'_mem hl_mem hlam_lt

/-- **Zero coherence recovers classical binary Shannon entropy.** -/
theorem zero_coherence_recovers_shannon {p : ℝ} :
    vnEnt2 p 0 = binEnt p := by
  unfold vnEnt2 lamPlus
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero,
    Real.sqrt_sq_eq_abs]
  by_cases h : 0 ≤ 2 * p - 1
  · rw [abs_of_nonneg h]
    have : (1 + (2 * p - 1)) / 2 = p := by ring
    rw [this]
  · rw [abs_of_neg (lt_of_not_ge h)]
    have : (1 + -(2 * p - 1)) / 2 = 1 - p := by ring
    rw [this, binEnt_symm]

/-- **Quantum dephasing and coherence-restoration heat floor (Reeb-Wolf balance).** -/
theorem quantum_dephasing_heat_floor {β ΔS_S Q_B I_SB D_rel : ℝ}
    (hβ : 0 < β) (hbal : ΔS_S + β * Q_B = I_SB + D_rel) (hI : 0 ≤ I_SB) (hD : 0 ≤ D_rel) :
    -ΔS_S / β ≤ Q_B ∧
    (∀ p c c' : ℝ, 0 ≤ p → p ≤ 1 → c ^ 2 ≤ p * (1 - p) → c' ^ 2 < c ^ 2 →
      ΔS_S = vnEnt2 p c - vnEnt2 p c' →
      0 < (vnEnt2 p c' - vnEnt2 p c) / β ∧ (vnEnt2 p c' - vnEnt2 p c) / β ≤ Q_B) := by
  have hmain : -ΔS_S / β ≤ Q_B := by
    rw [div_le_iff₀ hβ]
    linarith
  refine ⟨hmain, ?_⟩
  intro p c c' hp0 hp1 hpsd hc hΔ
  have hent := dephasing_strictly_increases_vonNeumann_entropy hp0 hp1 hpsd hc
  refine ⟨div_pos (sub_pos.mpr hent) hβ, ?_⟩
  have hneg : -ΔS_S = vnEnt2 p c' - vnEnt2 p c := by rw [hΔ]; ring
  rwa [hneg] at hmain

/-- Finite-time quantum protocol heat cost with `1 / τ` friction tail. -/
def protocolHeat (Q_min κ τ : ℝ) : ℝ := Q_min + κ / τ

/-- **Finite-time dissipation scales strictly as `1 / τ` and vanishes in the quasi-static limit.** -/
theorem finite_time_dissipation_inv_tau {Q_min κ : ℝ} (hκ : 0 < κ) :
    (∀ τ : ℝ, 0 < τ → Q_min < protocolHeat Q_min κ τ) ∧
    (∀ τ₁ τ₂ : ℝ, 0 < τ₁ → τ₁ < τ₂ →
      protocolHeat Q_min κ τ₂ < protocolHeat Q_min κ τ₁) ∧
    (∀ ε : ℝ, 0 < ε → ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ τ : ℝ, τ₀ ≤ τ →
      protocolHeat Q_min κ τ - Q_min < ε) := by
  refine ⟨?_, ?_, ?_⟩
  · intro τ hτ
    unfold protocolHeat
    linarith [div_pos hκ hτ]
  · intro τ₁ τ₂ h1 h12
    unfold protocolHeat
    have : κ / τ₂ < κ / τ₁ := div_lt_div_of_pos_left hκ h1 h12
    linarith
  · intro ε hε
    refine ⟨κ / ε + 1, by positivity, ?_⟩
    intro τ hτ
    unfold protocolHeat
    have hτpos : 0 < τ := by
      have : 0 < κ / ε := div_pos hκ hε
      linarith
    have hgt : κ / ε < τ := by linarith
    have hmul : κ < ε * τ := by
      have := (div_lt_iff₀ hε).mp hgt
      linarith
    have hdiv : κ / τ < ε := (div_lt_iff₀ hτpos).mpr (by linarith)
    linarith

end

end DimensionalUnification.Hangs.QuantumSecondLaw

#print axioms DimensionalUnification.Hangs.QuantumSecondLaw.purity_strictly_drops_under_dephasing
#print axioms DimensionalUnification.Hangs.QuantumSecondLaw.dephasing_strictly_increases_vonNeumann_entropy
#print axioms DimensionalUnification.Hangs.QuantumSecondLaw.zero_coherence_recovers_shannon
#print axioms DimensionalUnification.Hangs.QuantumSecondLaw.quantum_dephasing_heat_floor
#print axioms DimensionalUnification.Hangs.QuantumSecondLaw.finite_time_dissipation_inv_tau
