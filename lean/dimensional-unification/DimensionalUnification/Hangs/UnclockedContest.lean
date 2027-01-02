import DimensionalUnification.Hangs.Hysteresis

/-!
# Unclocked contests in one whole (Premise 31)

Premise 31 (author, 21–22 December 2026): "Like the information geometry inside of an intelligence
is upstream of space-time, and thus kind of timeless. So you don't have to worry about time when
you're doing competitive games. It's a solid, timeless structure kind of thing, but it does change
through meta time."

Two parts of one prime whole hold phase relations `k : ι → Relation` at wanted values
`c : ι → ModePhase`. There is no clock coordinate here: a contest is an ordered sequence of probes
`(q, v)` in metatime. Each probe either fits the held geometry or creates a conflict that forces
at least one relation to be rejected (dropped) or recommitted (backed by a fresh mode).

* `compatible_probe_no_cost`: a probe that respects every integer dependence among the held
  relations is absorbed with zero dropped relations and zero fresh modes (`Hysteresis.can_all_hold`).
* `conflict_forces_reject_or_recommit`: if a probe clashes with a previously compatible geometry,
  any resolution — dropping relations or backing them with fresh modes (`Hysteresis.let_go_or_go_up`)
  — must touch a nonempty set (`1 ≤ S.card`).
* `k_disjoint_conflicts_drain_capacity`: `m` pairwise-disjoint incompatible probe groups force any
  joint resolution to reject or recommit at least `m` relations (`m ≤ S.card`).
* `probe_reduces_shared_dimension`: locking a valid stack `P` of `k` cross-relations on modes `V`
  lowers the remaining free dimension to `V.card - P.length`, while every individual lock step is
  reversible and Haar-measure-preserving.
* `timeless_reconfiguration_between_probes`: between probes, any compatible pattern is at most half
  a turn away (`Hysteresis.half_a_turn`), and the whole's own evolution approaches it to any
  tolerance `ε > 0` past any label `a` (`Hysteresis.flow_turns_near`) without writing a record.

**What is taken.** That an agent's held geometry is represented as phase relations in the prime
whole, and that probes ask for additional phase relations to hold simultaneously.

**What is not shown.** Payoffs or optimal probe selection (`ProbeGame` has both, for one contest); the detection threshold that triggers a
commit (premises 20 and 27); finite-energy bounds on fresh recommit modes (see `NonnegativeEnergy`).
-/

namespace DimensionalUnification.Hangs.UnclockedContest

open Finsupp
open DimensionalUnification.Whole DimensionalUnification.Hysteresis

noncomputable section

/-- A family of phase relations can hold simultaneously in one state of the prime whole. -/
def Compatible {ι : Type*} (k : ι → Relation) (c : ι → ModePhase) : Prop :=
  ∃ θ : State, ∀ i, relPhase θ (k i) = c i

/-- `relPhase` as an additive homomorphism of the whole for a fixed relation `r`. -/
def relPhaseHom (r : Relation) : State →+ ModePhase where
  toFun θ := relPhase θ r
  map_zero' := by simp [relPhase_eq]
  map_add' θ φ := relPhase_add θ φ r

/-- **Compatible probes cost nothing.** Extending `(k, c)` with a probe `(q, v)` that respects
every integer dependence among the relations succeeds in one state of the whole with zero dropped
relations and zero fresh modes. -/
theorem compatible_probe_no_cost {ι : Type*} (k : ι → Relation) (c : ι → ModePhase)
    (q : Relation) (v : ModePhase)
    (hdep : ∀ z : Option ι →₀ ℤ,
      linearCombination ℤ (Option.elim' q k) z = 0 →
      linearCombination ℤ (Option.elim' v c) z = 0) :
    Compatible (Option.elim' q k) (Option.elim' v c) :=
  (can_all_hold (Option.elim' q k) (Option.elim' v c)).mpr hdep

/-- **Any conflicting probe forces at least one reject or recommit.** If `(k, c)` is compatible
and adding probe `(q, v)` destroys compatibility, then every resolution set `S` that either drops
relations or backs them with fresh modes (`let_go_or_go_up`) is nonempty (`1 ≤ S.card`). -/
theorem conflict_forces_reject_or_recommit {ι : Type*} [DecidableEq ι] (k : ι → Relation)
    (c : ι → ModePhase)
    (q : Relation) (v : ModePhase)
    (_hcompat : Compatible k c)
    (hclash : ¬ Compatible (Option.elim' q k) (Option.elim' v c))
    (S : Finset (Option ι))
    (hres : ∃ (θ : State) (y : Option ι → ModePhase),
      ∀ i, relPhaseHom (Option.elim' q k i) θ + (if i ∈ (S : Set (Option ι)) then y i else 0) =
        Option.elim' v c i) :
    S.Nonempty ∧ 1 ≤ S.card := by
  classical
  have hrest : ∃ θ : State, ∀ i : Option ι, i ∉ (S : Set (Option ι)) →
      relPhaseHom (Option.elim' q k i) θ = Option.elim' v c i :=
    (let_go_or_go_up (fun i => relPhaseHom (Option.elim' q k i)) (Option.elim' v c)
      (S : Set (Option ι))).mp hres
  have hne : S.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    obtain ⟨θ, hθ⟩ := hrest
    exact hclash ⟨θ, fun i => by simpa [hempty, relPhaseHom] using hθ i (by simp [hempty])⟩
  exact ⟨hne, Nat.succ_le_of_lt hne.card_pos⟩

/-- **Disjoint conflicts strictly drain capacity in metatime.** Given `m` pairwise-disjoint probe
groups `B j`, each individually incompatible, any resolution set `S` whose complement is compatible
satisfies `m ≤ S.card`. -/
theorem k_disjoint_conflicts_drain_capacity {ι : Type*} [DecidableEq ι] {m : ℕ}
    (k : ι → Relation) (c : ι → ModePhase)
    (B : Fin m → Finset ι)
    (hdisj : Pairwise fun i j => Disjoint (B i) (B j))
    (hincompat : ∀ j : Fin m, ¬ Compatible (fun i : B j => k i.1) (fun i : B j => c i.1))
    (S : Finset ι)
    (hres : ∃ (θ : State) (y : ι → ModePhase),
      ∀ i, relPhaseHom (k i) θ + (if i ∈ (S : Set ι) then y i else 0) = c i) :
    m ≤ S.card := by
  classical
  obtain ⟨θ, hθ⟩ := (let_go_or_go_up (fun i => relPhaseHom (k i)) c (S : Set ι)).mp hres
  have hhit : ∀ j : Fin m, (B j ∩ S).Nonempty := by
    intro j
    by_contra hnone
    rw [Finset.not_nonempty_iff_eq_empty] at hnone
    apply hincompat j
    refine ⟨θ, fun i => ?_⟩
    have hnot : i.1 ∉ (S : Set ι) := by
      intro hiS
      have hmem : i.1 ∈ B j ∩ S := Finset.mem_inter.mpr ⟨i.2, hiS⟩
      simp [hnone] at hmem
    simpa [relPhaseHom] using hθ i.1 hnot
  have hpart : ∀ j : Fin m, 1 ≤ (B j ∩ S).card := fun j => Nat.succ_le_of_lt (hhit j).card_pos
  have hdisj_inter : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin m)) : Set (Fin m))
      (fun j => B j ∩ S) := by
    intro i _ j _ hij
    exact (hdisj hij).mono Finset.inter_subset_left Finset.inter_subset_left
  have hsub : (Finset.univ : Finset (Fin m)).biUnion (fun j => B j ∩ S) ⊆ S := by
    intro x hx
    obtain ⟨_, _, hx⟩ := Finset.mem_biUnion.mp hx
    exact (Finset.mem_inter.mp hx).2
  calc
    m = ∑ _j : Fin m, 1 := by simp
    _ ≤ ∑ j : Fin m, (B j ∩ S).card := Finset.sum_le_sum fun j _ => hpart j
    _ = ((Finset.univ : Finset (Fin m)).biUnion (fun j => B j ∩ S)).card :=
        (Finset.card_biUnion hdisj_inter).symm
    _ ≤ S.card := Finset.card_le_card hsub

/-- **Each locked cross-relation reduces free dimension by one while staying reversible.** Locking
a valid stack `P` on mode set `V` lowers `dimension V P` to `V.card - P.length`, and every lock
step `L.act` is an involution preserving Haar measure. -/
theorem probe_reduces_shared_dimension (V : Finset Nat.Primes) {P : Program} (hP : Good P) :
    dimension V P = V.card - P.length ∧
    ∀ L ∈ P, Function.Involutive L.act ∧ MeasureTheory.MeasurePreserving L.act haar haar :=
  ⟨dimension_eq V hP, fun L _ => ⟨L.act_act, L.measurePreserving_act⟩⟩

/-- **Timeless reconfiguration between probes.** For any finite compatible geometry `(k, c)` and
any starting state `θ` of the prime whole, the target pattern is at most half a turn away across
all modes simultaneously, and the whole's own reversible evolution approaches it within any `ε > 0`
past any label `a` without writing a single record. -/
theorem timeless_reconfiguration_between_probes {ι : Type*} [Fintype ι]
    (k : ι → Relation) (c : ι → ModePhase) (θ : State)
    (hcompat : Compatible k c) {ε : ℝ} (hε : 0 < ε) (a : ℝ) :
    (∃ v : Nat.Primes → ℝ, (∀ p, |v p| ≤ Real.pi) ∧
      ∀ i, relPhase (θ + fun p => (v p : ModePhase)) (k i) = c i) ∧
    (∃ t ≥ a, ∀ i, dist (relPhase (θ + flow t) (k i)) (c i) < ε) :=
  ⟨half_a_turn hcompat θ, flow_turns_near k c θ hcompat hε a⟩

end

end DimensionalUnification.Hangs.UnclockedContest

#print axioms DimensionalUnification.Hangs.UnclockedContest.compatible_probe_no_cost
#print axioms DimensionalUnification.Hangs.UnclockedContest.conflict_forces_reject_or_recommit
#print axioms DimensionalUnification.Hangs.UnclockedContest.k_disjoint_conflicts_drain_capacity
#print axioms DimensionalUnification.Hangs.UnclockedContest.probe_reduces_shared_dimension
#print axioms DimensionalUnification.Hangs.UnclockedContest.timeless_reconfiguration_between_probes
