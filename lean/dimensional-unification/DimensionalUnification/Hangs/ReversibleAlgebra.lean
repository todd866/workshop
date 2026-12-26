import DimensionalUnification.Hangs.Hysteresis
import DimensionalUnification.Hangs.WholeJoin

/-!
# The reversible algebra of the prime whole (Premise 33)

Premise 33 (author, 22 December 2026): "When you hear pure math, then think purely this is how the
reversible realm of the universe works."

This file packages the exact algebraic and measure-theoretic structure of the reversible substrate,
contrasted directly with the non-invertible, non-translatable shadows produced by finite readings:

* `flowPerm`, `flowPerm_hom`: the whole's evolution acts as a group homomorphism `ℝ → Equiv.Perm State`
  preserving Haar measure (`MeasurePreserving (flowPerm t) haar haar`).
* `lockPerm`, `lockPerm_involution_and_haar`: every hysteresis lock acts as a measure-preserving
  involution (`lockPerm L * lockPerm L = 1`).
* `made_is_bijective`: every controlled-lock program (`Hysteresis.Made T`) is a bijection on `State`.
* `unique_factorization_gives_lossless_flow`: unique prime factorisation gives non-vanishing
  combination frequencies (`Whole.frequency_ne_zero`), injective non-repeating flow
  (`Whole.flow_injective`), and visits to every finite phase window past any `a` (`Whole.visits_after`).
* `record_shadow_loses_invertibility`: dropping a lock's storage mode makes recovery impossible
  (`Hysteresis.view_cannot_undo`), and two disjoint finite prime readouts never translate into each
  other along the flow (`WholeJoin.never_translates`).

**What is taken.** The prime-oscillator state space `State = Nat.Primes → ModePhase` and its Haar
measure.

**What is not shown.** That every mathematical group or category is realised as a physical coupling
in the whole, or which controlled-lock programs occur in nature.
-/

namespace DimensionalUnification.Hangs.ReversibleAlgebra

open MeasureTheory Function
open DimensionalUnification.Whole DimensionalUnification.Hysteresis DimensionalUnification.WholeJoin

noncomputable section

/-- The reversible flow at label `t` as a permutation of the prime whole. -/
def flowPerm (t : ℝ) : Equiv.Perm State := Equiv.addLeft (flow t)

/-- A hysteresis lock `L` as a permutation of the prime whole. -/
def lockPerm (L : Lock) : Equiv.Perm State := L.equiv.toEquiv

/-- **The flow acts as a Haar-measure-preserving group homomorphism `ℝ → Perm State`.** -/
theorem flowPerm_hom (t₁ t₂ : ℝ) :
    flowPerm 0 = 1 ∧
    flowPerm (t₁ + t₂) = flowPerm t₁ * flowPerm t₂ ∧
    MeasurePreserving (flowPerm t₁) haar haar := by
  refine ⟨?_, ?_, measurePreserving_add_left haar (flow t₁)⟩
  · ext θ p
    simp [flowPerm, flow]
  · ext θ p
    change (flow (t₁ + t₂) + θ) p = (flow t₁ + (flow t₂ + θ)) p
    simp only [flow, Pi.add_apply]
    have hadd : ((t₁ + t₂) * Real.log (p.val : ℝ) : ℝ) =
        t₁ * Real.log (p.val : ℝ) + t₂ * Real.log (p.val : ℝ) := by ring
    rw [hadd, AddCircle.coe_add, add_assoc]

/-- **Every lock is a Haar-measure-preserving involution.** -/
theorem lockPerm_involution_and_haar (L : Lock) :
    lockPerm L * lockPerm L = 1 ∧ MeasurePreserving (lockPerm L) haar haar := by
  refine ⟨?_, L.measurePreserving_act⟩
  ext θ p
  exact congrFun (L.act_act θ) p

/-- **Every controlled-lock program is a bijection on the whole.** -/
theorem made_is_bijective {T : State → State} (hT : Made T) : Bijective T :=
  hT.bijective

/-- **Number-theoretic foundation of lossless flow.** Unique factorisation yields non-vanishing
frequencies, injective non-repeating flow, and visits to every finite reading window past any `a`. -/
theorem unique_factorization_gives_lossless_flow :
    (∀ {k : Nat.Primes →₀ ℤ}, k ≠ 0 → frequency k ≠ 0) ∧
    Injective flow ∧
    (∀ {d : ℕ} (p : Fin d → Nat.Primes), Injective p →
      ∀ (L : Fin d → ℕ) [∀ X, NeZero (L X)] (c : Phase L) (a : ℝ),
        ∃ t > a, reading p t ∈ window L c) :=
  ⟨fun hk => frequency_ne_zero hk, flow_injective, fun p hp L _ c a => visits_after p hp L c a⟩

/-- **Low-dimensional shadows break invertibility and translation.** Omitting storage mode `L.r`
prevents recovering `relPhase θ L.k`, and disjoint finite prime readouts (`e > 0`, `N ≥ 2`) never
translate into each other along the flow. -/
theorem record_shadow_loses_invertibility (L : Lock)
    {N d e : ℕ} [NeZero N] {p : Fin d → Nat.Primes} {q : Fin e → Nat.Primes}
    (hp : Injective p) (hq : Injective q) (hpq : ∀ X Y, p X ≠ q Y)
    (he : 0 < e) (hN : 2 ≤ N) (s : ℝ) :
    (¬ ∃ g : ({r // r ≠ L.r} → ModePhase) → ModePhase, ∀ θ, g (fun r => L.act θ r) = relPhase θ L.k) ∧
    (¬ ∃ τ : (Fin d → ZMod N) → (Fin e → ZMod N), ∀ t > s, τ (sees N p t) = sees N q t) :=
  ⟨L.view_cannot_undo, never_translates hp hq hpq he hN s⟩

end

end DimensionalUnification.Hangs.ReversibleAlgebra

#print axioms DimensionalUnification.Hangs.ReversibleAlgebra.flowPerm_hom
#print axioms DimensionalUnification.Hangs.ReversibleAlgebra.lockPerm_involution_and_haar
#print axioms DimensionalUnification.Hangs.ReversibleAlgebra.made_is_bijective
#print axioms DimensionalUnification.Hangs.ReversibleAlgebra.unique_factorization_gives_lossless_flow
#print axioms DimensionalUnification.Hangs.ReversibleAlgebra.record_shadow_loses_invertibility
