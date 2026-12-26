import DimensionalUnification.Hangs.Hysteresis
import Mathlib.Probability.Independence.Basic

/-!
# Two coupled oscillators: resonances of many modes

The author (23 December 2026): "If two high dimensional oscillators don't immediately sync up, but they're held in communication, they'll form nth
dimensional correlations that minimize free energy." This file proves the parts of that for the prime whole, one relation at a time, with the
coupling put in, and that some locks then make themselves.

**The setting.** Two oscillators, each a set of prime modes: one has the modes `p i` and the other `q i`. The pair `i` is detuned by `log (q i) -
log (p i)`, which is never zero. A relation between the two (`interRelation`) moves quanta of several pairs at once, and its detuning is the sum of
theirs, with signs (`frequency_interRelation`).

**Detunings cancel.**
* `exists_small_detuning`: however large the detuning of each pair, some relation between `n` pairs, which takes each mode at most once, is detuned
  by no more than all of them together over `2 ^ n - 1`. This is the counting argument of `Hysteresis.slow_lock`, for two oscillators and detunings
  of either sign.
* `small_detuning_needs_many`: among modes up to `N` it has to be many. A relation that takes no mode more than `C` times is detuned by at least `1
  / N ^ (C m)` when it joins `m` modes. This is `Hysteresis.drift_lower_bound` with modes taken more than once. Without the bound `N` it fails: two
  large primes that lie close are a pair that is nearly resonant.
* `no_part_shows`: leave out any one mode that a relation joins. In the uniform state, what all the other modes show is independent of the relation.
  So fixing the relation leaves every such part of the whole as it was, and it shows only in all of its modes together. This holds for a relation of
  two modes as well.

**Free energy.** Give a relation with the detuning `ν` a coupling `K`. Its two levels move to `ν / 2 ± √((ν / 2)² + K²)` (`levels`), and
`freeEnergyDrop` is how far that lowers the free energy at the temperature `T`.
* `freeEnergyDrop_lt`: the smaller the detuning, the more the coupling lowers the free energy.
* `many_modes_favoured`: **so with enough modes, a relation between more than one pair lowers the free energy more than any one pair can**, for the
  same coupling. Each pair is taken to be detuned by `δ` or more (`more_than_one_pair`).

**Coupled for a time.**
* `motion`, `transfer_le_max`: this is Rabi oscillation. The transfer probability is never more than `K² / ((ν / 2)² + K²)`, however long one waits,
  and it reaches that. A detuned pair never transfers fully (`pair_stuck`).
* `transfer_complete`: let the coupling get weaker by a factor `l` for each mode that a relation joins, with `1 < 2 l²`. With enough modes some
  relation still goes over as fully as one likes.

**A lock that makes itself.** A lock of `Hysteresis` takes each wave to one other, and that one back. Give that exchange a coupling `K`.
* `coupled_motion`: then the motion of the whole is solved exactly, for all of its waves at once. Each wave and its partner are two levels, and the
  gap between them is what the lock costs (`gap_eq`): the quanta that go over, times the **detuning of the lock**, the frequency of its relation less
  that of its fresh mode (`lockDetuning`).
* `goes_over`: so nothing has to put the lock in. It is made as fully as `K²` over `K²` plus the square of half that gap, and no more.
* `keeps_step`: what is locked keeps step with the phase the fresh mode would have had, but for the same detuning. **So the lock that makes itself
  most fully, the one that costs least and the one that lasts longest are the same one.** The detuning is never zero (`lockDetuning_ne_zero`).

**Which locks make themselves, and where they run out.** Let nothing couple relations as such. Couple each mode `p` by itself, with the strength
`p ^ (-s)`, and let what moves many quanta take the product (`strength`). A relation of many modes is then coupled weakly. It can also be detuned by
very little, and the two race. The same number settles both: the **height** of the relation, its modes multiplied together.
* `detuned_at_least`: no relation is detuned by less than half of one over the root of its height, and neighbours come that close (`neighbours`).
* `locks_run_out`: **so for `s > 1/2` only finitely many relations ever go over by a given amount.**
* `locks_never_run_out`: **for `s < 1/2` there are locks beyond any size that go over as fully as one likes, and at `s = 1/2` there are locks beyond
  any size that go over by a set amount.**
* In the state at `β` the modes have the Boltzmann weights `p ^ (-β)`, and the amplitude is the root of the weight, so `s = β / 2`. **Then `s = 1/2`
  is the fold, `β = 1`.** That the coupling goes by the amplitude is a reading, the one `SharedModes` has for its weights. It is not derived. If it
  went by the weight itself, the change would come at `β = 1/2`.

**Pieces that fit.** The author (23 December 2026): "It's a big jigsaw puzzle with high dimensional programmable joins."
* `height_join`: when two relations are joined, a mode that one gives and the other takes drops out, and the height comes down by the square of what
  drops out (`fit`).
* `strength_join`: **so the better two pieces fit, the more strongly the join is coupled**, and at the fold the gain is the fit itself. Pieces that
  share no mode gain nothing.

**Whole numbers that lie close** are examples of such relations in the whole, though they may take a mode more than once.
* `neighbours`: the relation between `n` and `n + 1` is detuned by less than `1 / n`, and no mode is on both sides.
* `pairs_are_rare`: among neighbours, the relation joins two modes only when both numbers are powers of one prime, and then one is a power of `2`.
  Up to a million there are 13 such `n` (counted, not proved), and the average is between five and six modes.
* `exists_two`: there are two such oscillators, with modes without end and no pair detuned by less than `log 2`.

**What is known already.** All of the pieces. That detuned oscillators lock through resonances of higher order is standard (Komarov and Pikovsky
2015), and so are two coupled levels. For the primes: a fixed finite set of them makes only finitely many neighbours `n`, `n + 1` (Størmer's
theorem), and a sum of logarithms of primes cannot be too near zero (Baker 1966). The levels `log n` and their partition function `ζ` are Julia's
gas (1990). What is added is the statement for prime modes, and the joining of these.

**What is taken.** The coupling `K`. The whole's own evolution has none. In `many_modes_favoured`, that a relation of many has the same coupling as
a pair. `transfer_complete` lets it be weaker, down to a limit. In `strength`, that each mode is coupled by a power of itself, and the product. The Boltzmann weights for the free energy, where a relation is treated as two
levels, alone.

**What is not shown.** That a lock stays made: with the coupling left on, it comes undone again after as long as it took. No state is followed to its
free energy minimum, and many locks at once are not treated. Why the modes are coupled at all. In ordinary systems the coupling falls fast with the
number of modes, and then the limits here and in `transfer_complete` matter.
Any connection to the zeros of `ζ`, whose correlations are reported to follow those of quantum energy levels (Montgomery 1973; Rudnick and Sarnak
1996 for a class of test functions; Bogomolny and Keating 1996 by a heuristic from correlations of primes).
-/

namespace DimensionalUnification.CoupledOscillators

open MeasureTheory Filter Topology ProbabilityTheory Finsupp
open DimensionalUnification.Whole DimensionalUnification.Hysteresis

noncomputable section

/-! ## Two oscillators -/

variable {ι : Type*} [Fintype ι]

/-- The detuning of the pair `i`: one oscillator has the mode `p i`, the other has `q i`. -/
def detuning (p q : ι → Nat.Primes) (i : ι) : ℝ := Real.log (q i).val - Real.log (p i).val

/-- A relation between the two oscillators: `z i` quanta of the pair `i` go over from the one to the other. -/
def interRelation (p q : ι → Nat.Primes) (z : ι → ℤ) : Relation := ∑ i, z i • (single (q i) 1 - single (p i) 1)

theorem frequency_interRelation (p q : ι → Nat.Primes) (z : ι → ℤ) : frequency (interRelation p q z) = ∑ i, z i * detuning p q i := by
  simp only [frequency_eq, interRelation, map_sum, map_smul, map_sub, zsmul_eq_mul, detuning]
  simp

variable {p q : ι → Nat.Primes}

theorem interRelation_q (h : Function.Injective (Sum.elim p q)) (z : ι → ℤ) (i : ι) : interRelation p q z (q i) = z i := by
  classical
  have a : ∀ j, q j = q i ↔ j = i := fun j => ⟨fun e => by simpa using h (a₁ := .inr j) (a₂ := .inr i) (by simpa using e), fun e => by rw [e]⟩
  have b : ∀ j, p j ≠ q i := fun j e => by simpa using h (a₁ := .inl j) (a₂ := .inr i) (by simpa using e)
  simp [interRelation, Finsupp.finsetSum_apply, single_apply, a, b]

theorem interRelation_p (h : Function.Injective (Sum.elim p q)) (z : ι → ℤ) (i : ι) : interRelation p q z (p i) = -z i := by
  classical
  have a : ∀ j, p j = p i ↔ j = i := fun j => ⟨fun e => by simpa using h (a₁ := .inl j) (a₂ := .inl i) (by simpa using e), fun e => by rw [e]⟩
  have b : ∀ j, q j ≠ p i := fun j e => by simpa using h (a₁ := .inr j) (a₂ := .inl i) (by simpa using e)
  simp [interRelation, Finsupp.finsetSum_apply, single_apply, a, b]

/-- **THEOREM** (detunings cancel between two oscillators). However large the detuning of each pair, some relation between them, which takes each
mode at most once, is detuned by no more than all of them together over `2 ^ n - 1`. -/
theorem exists_small_detuning [Nonempty ι] (p q : ι → Nat.Primes) :
    ∃ z : ι → ℤ, z ≠ 0 ∧ (∀ i, |z i| ≤ 1) ∧ |frequency (interRelation p q z)| ≤ (∑ i, |detuning p q i|) / (2 ^ Fintype.card ι - 1) := by
  classical
  obtain ⟨I, J, hIJ, h⟩ := detunings_cancel (detuning p q)
  refine ⟨fun i => (if i ∈ I then 1 else 0) - if i ∈ J then 1 else 0, fun e => hIJ ?_, fun i => ?_, ?_⟩
  · ext i
    have := congrFun e i
    by_cases a : i ∈ I <;> by_cases b : i ∈ J <;> simp [a, b] at this ⊢
  · by_cases a : i ∈ I <;> by_cases b : i ∈ J <;> simp [a, b]
  · rw [frequency_interRelation]
    convert h using 2
    simp [sub_mul, Finset.sum_sub_distrib, Finset.sum_ite_mem]

/-! ## It takes many -/

/-- **The height of a relation**: every mode it joins, once for each quantum it moves, multiplied together. -/
def height (k : Relation) : ℕ := k.prod fun s z => s.val ^ z.natAbs

theorem height_pos (k : Relation) : 0 < height k := Finset.prod_pos fun s _ => pow_pos s.2.pos _

/-- A relation has two sides, the whole numbers `U` and `D`. Its height is their product, and its detuning is the difference of their logarithms. -/
theorem sides (k : Relation) : ∃ U D : ℕ, 0 < U ∧ 0 < D ∧ U * D = height k ∧ frequency k = Real.log U - Real.log D := by
  have pos : ∀ s : Nat.Primes, (s.val : ℝ) ≠ 0 := fun s => by exact_mod_cast s.2.ne_zero
  refine ⟨∏ s ∈ k.support, s.val ^ (k s).toNat, ∏ s ∈ k.support, s.val ^ (-k s).toNat, Finset.prod_pos fun s _ => pow_pos s.2.pos _,
    Finset.prod_pos fun s _ => pow_pos s.2.pos _, ?_, ?_⟩
  · rw [← Finset.prod_mul_distrib, height, Finsupp.prod]
    exact Finset.prod_congr rfl fun s _ => by rw [← pow_add]; congr 1; omega
  · simp only [Nat.cast_prod, Nat.cast_pow]
    rw [Real.log_prod fun s _ => pow_ne_zero _ (pos s), Real.log_prod fun s _ => pow_ne_zero _ (pos s), ← Finset.sum_sub_distrib, frequency,
      Finsupp.sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Real.log_pow, Real.log_pow, ← sub_mul]
    congr 1
    have := Int.toNat_sub_toNat_neg (k s)
    exact_mod_cast this.symm

/-- **THEOREM** (it takes many). Let a relation take no mode more than `C` times, and no mode of frequency above `log N`. The smaller its detuning,
the more modes it joins. -/
theorem small_detuning_needs_many {k : Relation} (hk : k ≠ 0) {C N : ℕ} (hC : ∀ s, (k s).natAbs ≤ C) (hN : ∀ s ∈ k.support, s.val ≤ N) :
    1 ≤ |frequency k| * (N : ℝ) ^ (C * k.support.card) := by
  obtain ⟨U, D, U0, D0, UD, f⟩ := sides k
  have hU : U * D ≤ N ^ (C * k.support.card) := by
    rw [UD, height, Finsupp.prod, mul_comm C, pow_mul, ← Finset.prod_const, ← Finset.prod_pow]
    exact Finset.prod_le_prod fun s hs => (Nat.pow_le_pow_right s.2.pos (hC s)).trans (Nat.pow_le_pow_left (hN s hs) _)
  have ne : U ≠ D := fun e => frequency_ne_zero hk (by rw [f, e, sub_self])
  rw [f]
  exact_mod_cast log_gap U0 D0 ne ((Nat.le_mul_of_pos_right U D0).trans hU) ((Nat.le_mul_of_pos_left D U0).trans hU)

/-- A relation is detuned by at least half of one over the root of its height. -/
theorem detuned_at_least {k : Relation} (hk : k ≠ 0) : 1 ≤ 4 * frequency k ^ 2 * height k := by
  obtain ⟨U, D, U0, D0, UD, f⟩ := sides k
  have ne : U ≠ D := fun e => frequency_ne_zero hk (by rw [f, e, sub_self])
  rw [← UD, f]
  clear UD f
  wlog h : D < U generalizing U D
  · have := this D U D0 U0 ne.symm (by omega)
    rwa [← neg_sub, neg_sq, mul_comm D U] at this
  have d0 : (0 : ℝ) < D := by exact_mod_cast D0
  have u0 : (0 : ℝ) < U := by exact_mod_cast U0
  have d1 : (1 : ℝ) ≤ D := by exact_mod_cast D0
  have hu : (D : ℝ) + 1 ≤ U := by exact_mod_cast h
  have g : 1 / (2 * D : ℝ) ≤ Real.log U - Real.log D := by
    have h1 := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < (D + 1) / D by positivity)
    rw [Real.log_div (by positivity) d0.ne', inv_div] at h1
    have h2 : 1 / (2 * D : ℝ) ≤ 1 - D / (D + 1) := by
      rw [one_sub_div (by positivity)]; exact div_le_div₀ (by linarith) (by linarith) (by positivity) (by linarith)
    linarith [Real.log_le_log (by positivity) hu]
  have g2 := pow_le_pow_left₀ (by positivity) g 2
  push_cast
  calc (1 : ℝ) ≤ U / D := by rw [le_div_iff₀ d0]; linarith
    _ = 4 * (1 / (2 * D)) ^ 2 * (U * D) := by field_simp; ring
    _ ≤ _ := by gcongr

/-- Only finitely many relations have a height up to `N`. -/
theorem finite_height (N : ℕ) : {k : Relation | height k ≤ N}.Finite := by
  have low : ∀ {k : Relation}, height k ≤ N → ∀ s ∈ k.support, s.val ^ (k s).natAbs ≤ N := fun {k} h s hs =>
    (Finset.single_le_prod (f := fun s : Nat.Primes => s.val ^ (k s).natAbs) (fun s _ => Nat.one_le_pow _ _ s.2.pos) hs).trans h
  have fin : (Set.pi Set.univ fun _ : Fin (N + 1) => Set.Icc (-(N : ℤ)) N).Finite := Set.Finite.pi fun _ => Set.finite_Icc _ _
  refine Set.Finite.of_injOn (f := fun (k : Relation) (i : Fin (N + 1)) => if h : i.val.Prime then k ⟨i, h⟩ else 0) ?_ ?_ fin
  · intro k hk i _
    dsimp only
    split_ifs with h
    · by_cases z : k ⟨i, h⟩ = 0
      · rw [z]; simp
      · have := (Nat.lt_pow_self h.one_lt).le.trans (low hk _ (Finsupp.mem_support_iff.2 z))
        rw [Set.mem_Icc]; omega
    · simp
  · intro k hk l hl e
    ext s
    by_cases h : s.val ≤ N
    · have := congrFun e ⟨s.val, by omega⟩
      simp only [dite_eq_left s.2] at this
      exact this
    · have out : ∀ {k : Relation}, height k ≤ N → k s = 0 := fun {k} hk => by
        by_contra z
        exact h ((Nat.le_self_pow (Int.natAbs_ne_zero.2 z) _).trans (low hk s (Finsupp.mem_support_iff.2 z)))
      rw [out hk, out hl]

/-! ## No part of it shows -/

theorem exists_zsmul {z : ℤ} (hz : z ≠ 0) (h : ModePhase) : ∃ x : ModePhase, z • x = h := by
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective h
  refine ⟨((y / z : ℝ) : ModePhase), ?_⟩
  have : (z : ℝ) ≠ 0 := by exact_mod_cast hz
  rw [← AddCircle.coe_zsmul, zsmul_eq_mul, mul_div_cancel₀ _ this]

/-- **THEOREM** (no part of it shows). Leave out any one mode that a relation joins. In the uniform state, what all the other modes show is
independent of the relation. -/
theorem no_part_shows {k : Relation} {s : Nat.Primes} (hs : k s ≠ 0) :
    IndepFun (fun (θ : State) (r : {r // r ≠ s}) => θ r) (fun θ => relPhase θ k) haar := by
  let rest : State →+ ({r // r ≠ s} → ModePhase) := ⟨⟨fun θ r => θ r, rfl⟩, fun _ _ => rfl⟩
  let told : State →+ ModePhase := ⟨⟨fun θ => relPhase θ k, by simp [relPhase_eq]⟩, fun θ φ => relPhase_add θ φ k⟩
  have cr : Continuous rest := continuous_pi fun r => continuous_apply r.1
  have ct : Continuous told := continuous_relPhase k
  have surj : Function.Surjective (rest.prod told) := fun ⟨g, h⟩ => by
    classical
    let θ : State := fun r => if e : r = s then 0 else g ⟨r, e⟩
    obtain ⟨x, hx⟩ := exists_zsmul hs (h - relPhase θ k)
    refine ⟨θ + Pi.single s x, Prod.ext (funext fun r => ?_) ?_⟩
    · simp [rest, θ, r.2]
    · change relPhase (θ + Pi.single s x) k = h
      have : relPhase (Pi.single s x) k = k s • x := by
        rw [relPhase_eq, Finset.sum_eq_single_of_mem s (by simpa using hs) fun r _ hr => by simp [hr]]; simp
      rw [relPhase_add, this, hx]; abel
  have sr : Function.Surjective rest := fun g => (surj (g, 0)).imp fun _ h => congrArg Prod.fst h
  have st : Function.Surjective told := fun h => (surj (0, h)).imp fun _ h => congrArg Prod.snd h
  let μ₁ : Measure ({r // r ≠ s} → ModePhase) := Measure.addHaarMeasure ⊤
  let μ₂ : Measure ModePhase := Measure.addHaarMeasure ⊤
  have : IsProbabilityMeasure μ₁ := ⟨Measure.addHaarMeasure_self⟩
  have : IsProbabilityMeasure μ₂ := ⟨Measure.addHaarMeasure_self⟩
  have m1 := (AddMonoidHom.measurePreserving (μ := haar) (ν := μ₁) cr sr (by simp)).map_eq
  have m2 := (AddMonoidHom.measurePreserving (μ := haar) (ν := μ₂) ct st (by simp)).map_eq
  have m3 := (AddMonoidHom.measurePreserving (f := rest.prod told) (μ := haar) (ν := μ₁.prod μ₂) (cr.prodMk ct) surj (by simp)).map_eq
  change IndepFun rest told haar
  rw [indepFun_iff_map_prod_eq_prod_map_map cr.measurable.aemeasurable ct.measurable.aemeasurable]
  change Measure.map (rest.prod told) haar = (Measure.map rest haar).prod (Measure.map told haar)
  rw [m1, m2, m3]

/-! ## The free energy -/

/-- Half the splitting of the two levels of a relation with the detuning `ν`, when they are coupled by `K`: half the generalised Rabi frequency. -/
def halfSplitting (ν K : ℝ) : ℝ := √((ν / 2) ^ 2 + K ^ 2)

/-- Two levels `ν` apart, coupled by `K`, are at `ν / 2 ± halfSplitting ν K`. -/
theorem levels (ν K E : ℝ) : E * (E - ν) = K ^ 2 ↔ E = ν / 2 + halfSplitting ν K ∨ E = ν / 2 - halfSplitting ν K := by
  have h : halfSplitting ν K ^ 2 = (ν / 2) ^ 2 + K ^ 2 := Real.sq_sqrt (by positivity)
  constructor
  · intro e
    have : (E - ν / 2 - halfSplitting ν K) * (E - ν / 2 + halfSplitting ν K) = 0 := by linear_combination e - h
    rcases mul_eq_zero.1 this with h | h
    · left; linarith
    · right; linarith
  · rintro (rfl | rfl) <;> linear_combination h

/-- The free energy of the two levels, at the temperature `T`. -/
def free (T ν K : ℝ) : ℝ := -T * Real.log (Real.exp (-(ν / 2 + halfSplitting ν K) / T) + Real.exp (-(ν / 2 - halfSplitting ν K) / T))

/-- How far the coupling lowers it. -/
def freeEnergyDrop (T ν K : ℝ) : ℝ := free T ν 0 - free T ν K

theorem free_eq {T : ℝ} (hT : 0 < T) (ν K : ℝ) : free T ν K = ν / 2 - T * Real.log (2 * Real.cosh (halfSplitting ν K / T)) := by
  have : Real.exp (-(ν / 2 + halfSplitting ν K) / T) + Real.exp (-(ν / 2 - halfSplitting ν K) / T) = Real.exp (-(ν / 2) / T) *
    (2 * Real.cosh (halfSplitting ν K / T)) := by
    rw [Real.cosh_eq, mul_div_cancel₀ _ two_ne_zero, mul_add, ← Real.exp_add, ← Real.exp_add, add_comm]
    congr 2 <;> ring
  rw [free, this, Real.log_mul (Real.exp_pos _).ne' (mul_pos two_pos (Real.cosh_pos _)).ne', Real.log_exp]
  field_simp
  ring

theorem half_zero (ν : ℝ) : halfSplitting ν 0 = |ν| / 2 := by
  rw [halfSplitting, zero_pow two_ne_zero, add_zero, Real.sqrt_sq_eq_abs, abs_div, abs_two]

theorem half_abs (ν K : ℝ) : halfSplitting |ν| K = halfSplitting ν K := by rw [halfSplitting, halfSplitting, div_pow, sq_abs, ← div_pow]
theorem freeEnergyDrop_eq {T : ℝ} (hT : 0 < T) (ν K : ℝ) : freeEnergyDrop T ν K = T *
    (Real.log (Real.cosh (halfSplitting ν K / T)) - Real.log (Real.cosh (|ν| / 2 / T))) := by
  rw [freeEnergyDrop, free_eq hT, free_eq hT, half_zero, Real.log_mul two_ne_zero (Real.cosh_pos _).ne', Real.log_mul two_ne_zero
    (Real.cosh_pos _).ne']
  ring

theorem sinh_slope {r s : ℝ} (hr : 0 < r) (hs : r < s) : Real.sinh r * s < Real.sinh s * r := by
  have c : StrictConvexOn ℝ (Set.Ici 0) Real.sinh := by
    refine strictConvexOn_of_deriv2_pos (convex_Ici 0) Real.continuous_sinh.continuousOn fun x hx => ?_
    rw [interior_Ici] at hx
    simpa using Real.sinh_pos_iff.2 hx
  have s0 := hr.trans hs
  have := c.2 (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 s0.le) s0.ne (sub_pos.2 ((div_lt_one s0).2 hs)) (div_pos hr s0) (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.sinh_zero, div_mul_cancel₀ _ s0.ne'] at this
  rwa [div_mul_eq_mul_div, lt_div_iff₀ s0, mul_comm r] at this

theorem tanh_slope {x y : ℝ} (hx : 0 < x) (hy : x < y) : Real.tanh y * x < Real.tanh x * y := by
  have h := sinh_slope (sub_pos.2 hy) (show y - x < y + x by linarith)
  rw [Real.sinh_sub, Real.sinh_add] at h
  rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh, div_mul_eq_mul_div, div_mul_eq_mul_div, div_lt_div_iff₀ (Real.cosh_pos _)
    (Real.cosh_pos _)]
  nlinarith

/-- **THEOREM** (the nearer to resonance, the more it is favoured). A coupling lowers the free energy the more, the smaller the detuning. -/
theorem freeEnergyDrop_lt {T K ν ν' : ℝ} (hT : 0 < T) (hK : K ≠ 0) (h : |ν| < |ν'|) : freeEnergyDrop T ν' K < freeEnergyDrop T ν K := by
  let g : ℝ → ℝ := fun a => Real.log (Real.cosh (√(a ^ 2 + K ^ 2) / T)) - Real.log (Real.cosh (a / T))
  have K2 : 0 < K ^ 2 := by positivity
  have der : ∀ a, HasDerivAt g (Real.tanh (√(a ^ 2 + K ^ 2) / T) * (a / √(a ^ 2 + K ^ 2) / T) - Real.tanh (a / T) * (1 / T)) a := fun a => by
    have r : HasDerivAt (fun a : ℝ => √(a ^ 2 + K ^ 2) / T) (a / √(a ^ 2 + K ^ 2) / T) a := by
      have := (((hasDerivAt_pow 2 a).add_const (K ^ 2)).sqrt (by positivity)).div_const T
      refine this.congr_deriv ?_
      congr 1
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
      rw [mul_div_mul_left _ _ two_ne_zero]
    have l : ∀ {f : ℝ → ℝ} {f' x : ℝ}, HasDerivAt f f' x → HasDerivAt (fun x => Real.log (Real.cosh (f x))) (Real.tanh (f x) * f') x :=
      fun {f f' x} hf => by
      have := (hf.cosh).log (Real.cosh_pos _).ne'
      refine this.congr_deriv ?_
      rw [Real.tanh_eq_sinh_div_cosh]; ring
    exact (l r).sub (l ((hasDerivAt_id a).div_const T))
  have anti : StrictAntiOn g (Set.Ici 0) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici 0) (fun a _ => (der a).continuousAt.continuousWithinAt) fun a ha => ?_
    rw [interior_Ici] at ha
    have a0 : 0 < a := ha
    have lt : a < √(a ^ 2 + K ^ 2) := Real.lt_sqrt_of_sq_lt (by linarith)
    have R0 := a0.trans lt
    have := tanh_slope (div_pos a0 hT) (div_lt_div_of_pos_right lt hT)
    rw [(der a).deriv, sub_neg]
    have e1 : Real.tanh (√(a ^ 2 + K ^ 2) / T) * (a / √(a ^ 2 + K ^ 2) / T) = Real.tanh (√(a ^ 2 + K ^ 2) / T) * (a / T) / √(a ^ 2 + K ^ 2)
      := by field_simp
    rw [e1, div_lt_iff₀ R0]
    calc _ < Real.tanh (a / T) * (√(a ^ 2 + K ^ 2) / T) := this
      _ = _ := by ring
  have := anti (Set.mem_Ici.2 (by positivity : 0 ≤ |ν| / 2)) (Set.mem_Ici.2 (by positivity : 0 ≤ |ν'| / 2)) (by linarith)
  rw [freeEnergyDrop_eq hT, freeEnergyDrop_eq hT, ← half_abs ν, ← half_abs ν']
  exact mul_lt_mul_of_pos_left this hT

/-! ## Coupled for a time -/

/-- The two amplitudes at the time `t`: this is the one that has not gone over, and `ampGo` is the one that has. -/
def ampStay (ν K t : ℝ) : ℂ := Complex.exp (-(ν / 2 * t : ℝ) * Complex.I) *
    (Real.cos (halfSplitting ν K * t) + (ν / 2 / halfSplitting ν K * Real.sin (halfSplitting ν K * t) : ℝ) * Complex.I)
def ampGo (ν K t : ℝ) : ℂ := Complex.exp (-(ν / 2 * t : ℝ) * Complex.I) *
    (-(K / halfSplitting ν K * Real.sin (halfSplitting ν K * t) : ℝ) * Complex.I)
/-- The maximum transfer probability. -/
def maxTransfer (ν K : ℝ) : ℝ := K ^ 2 / ((ν / 2) ^ 2 + K ^ 2)

theorem half_pos {ν K : ℝ} (hK : K ≠ 0) : 0 < halfSplitting ν K := Real.sqrt_pos.2 (by positivity)

/-- Rabi oscillation: they start with nothing gone over, and obey Schrödinger's equation for two coupled levels. -/
theorem motion {K : ℝ} (hK : K ≠ 0) (ν t : ℝ) : ampStay ν K 0 = 1 ∧ ampGo ν K 0 = 0 ∧
    HasDerivAt (ampStay ν K) (-Complex.I * (K * ampGo ν K t)) t ∧ HasDerivAt (ampGo ν K) (-Complex.I * (K * ampStay ν K t + ν * ampGo ν K t)) t := by
  have R0 : (halfSplitting ν K : ℂ) ≠ 0 := by exact_mod_cast (half_pos hK).ne'
  have R2 : (halfSplitting ν K : ℂ) ^ 2 = (ν / 2) ^ 2 + K ^ 2 := by exact_mod_cast Real.sq_sqrt (by positivity : 0 ≤ (ν / 2) ^ 2 + K ^ 2)
  have e : HasDerivAt (fun t : ℝ => Complex.exp (-(ν / 2 * t : ℝ) * Complex.I))
    (Complex.exp (-(ν / 2 * t : ℝ) * Complex.I) * (-(ν / 2 : ℝ) * Complex.I)) t := by
    have := (((hasDerivAt_id t).const_mul (ν / 2)).ofReal_comp.neg.mul_const Complex.I).cexp
    simpa using this
  have c : HasDerivAt (fun t : ℝ => ((Real.cos (halfSplitting ν K * t) : ℝ) : ℂ))
    ((-Real.sin (halfSplitting ν K * t) * halfSplitting ν K : ℝ) : ℂ) t := by
    have := ((hasDerivAt_id t).const_mul (halfSplitting ν K)).cos.ofReal_comp
    simpa using this
  have s : ∀ a : ℝ, HasDerivAt (fun t : ℝ => ((a * Real.sin (halfSplitting ν K * t) : ℝ) : ℂ))
    ((a * (Real.cos (halfSplitting ν K * t) * halfSplitting ν K) : ℝ) : ℂ) t := fun a => by
    have := (((hasDerivAt_id t).const_mul (halfSplitting ν K)).sin.const_mul a).ofReal_comp
    simpa using this
  have I2 := Complex.I_sq
  have hh := mul_inv_cancel₀ R0
  refine ⟨by simp [ampStay], by simp [ampGo], ?_, ?_⟩
  · refine HasDerivAt.congr_deriv (f := ampStay ν K) (e.mul (c.add ((s (ν / 2 / halfSplitting ν K)).mul_const Complex.I))) ?_
    simp only [ampGo]
    generalize Complex.exp _ = E
    generalize Real.sin _ = S
    generalize Real.cos _ = C
    push_cast
    linear_combination -(E * S / halfSplitting ν K) * ((ν / 2) ^ 2 + K ^ 2) * I2 - (E * S / halfSplitting ν K) * R2 +
      (E * ν / 2 * C * Complex.I + E * halfSplitting ν K * S) * hh
  · refine HasDerivAt.congr_deriv (f := ampGo ν K) (e.mul ((s (K / halfSplitting ν K)).neg.mul_const Complex.I)) ?_
    simp only [ampGo, ampStay]
    generalize Complex.exp _ = E
    generalize Real.sin _ = S
    generalize Real.cos _ = C
    push_cast
    linear_combination -(E * K * C * Complex.I) * hh

theorem ampGo_sq {K : ℝ} (hK : K ≠ 0) (ν t : ℝ) : ‖ampGo ν K t‖ ^ 2 = maxTransfer ν K * Real.sin (halfSplitting ν K * t) ^ 2 := by
  have R2 : halfSplitting ν K ^ 2 = (ν / 2) ^ 2 + K ^ 2 := Real.sq_sqrt (by positivity)
  have : -((ν / 2 * t : ℝ) : ℂ) * Complex.I = ((-(ν / 2 * t) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [ampGo, norm_mul, this, Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul, norm_neg, Complex.norm_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs, sq_abs,
    mul_pow, div_pow, R2, maxTransfer]

/-- **THEOREM** (how much goes over). However long they are coupled, the transfer probability is no more than `maxTransfer`. And it is that much at
the time `π / 2` over `halfSplitting ν K`. -/
theorem transfer_le_max {K : ℝ} (hK : K ≠ 0) (ν : ℝ) : (∀ t, ‖ampGo ν K t‖ ^ 2 ≤ maxTransfer ν K) ∧ ‖ampGo ν K
    (Real.pi / 2 / halfSplitting ν K)‖ ^ 2 = maxTransfer ν K := by
  have m0 : 0 ≤ maxTransfer ν K := by rw [maxTransfer]; positivity
  refine ⟨fun t => ?_, ?_⟩
  · rw [ampGo_sq hK]; exact mul_le_of_le_one_right m0 (Real.sin_sq_le_one _)
  · rw [ampGo_sq hK, mul_div_cancel₀ _ (half_pos hK).ne', Real.sin_pi_div_two]; ring

/-! ## Many modes are favoured -/

theorem crosses {p q : ι → Nat.Primes} (h : Function.Injective (Sum.elim p q)) {z : ι → ℤ} (hz : z ≠ 0) :
    interRelation p q z ≠ 0 ∧ ∃ i, interRelation p q z (p i) ≠ 0 ∧ interRelation p q z (q i) ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hz
  have a : interRelation p q z (q i) ≠ 0 := by rw [interRelation_q h]; exact hi
  exact ⟨fun e => a (by rw [e]; rfl), i, by rw [interRelation_p h]; exact neg_ne_zero.2 hi, a⟩

/-- The first `n` pairs together have a relation detuned by no more than `2 n D / 2 ^ n`, if no pair is detuned by more than `D`. -/
theorem fit_of_bound {p q : ℕ → Nat.Primes} {D : ℝ} (hi : ∀ i, |detuning p q i| ≤ D) {n : ℕ} (hn : 1 ≤ n) :
    ∃ z : Fin n → ℤ, z ≠ 0 ∧ (∀ i, |z i| ≤ 1) ∧ |frequency (interRelation (fun j : Fin n => p j) (fun j => q j) z)| ≤ 2 * n * D / 2 ^ n := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨z, z0, z1, h⟩ := exists_small_detuning (fun j : Fin n => p j) (fun j => q j)
  refine ⟨z, z0, z1, h.trans ?_⟩
  have D0 : 0 ≤ D := (abs_nonneg _).trans (hi 0)
  have a : ∑ i : Fin n, |detuning (fun j : Fin n => p j) (fun j => q j) i| ≤ n * D := by
    calc _ ≤ ∑ _i : Fin n, D := Finset.sum_le_sum fun i _ => hi i
      _ = n * D := by simp
  have b : (2 : ℝ) ≤ 2 ^ n := by simpa using pow_le_pow_right₀ (one_le_two (α := ℝ)) hn
  rw [Fintype.card_fin, div_le_div_iff₀ (by linarith) (by positivity)]
  have : 0 ≤ (n : ℝ) * D := by positivity
  nlinarith [mul_le_mul_of_nonneg_right a (by positivity : (0 : ℝ) ≤ 2 ^ n)]

/-- A relation that is nearer to resonance than every pair goes across more than one pair. -/
theorem more_than_one_pair {p q : ι → Nat.Primes} {δ : ℝ} (lo : ∀ i, δ ≤ |detuning p q i|) {z : ι → ℤ} (z0 : z ≠ 0)
    (h : |frequency (interRelation p q z)| < δ) : ∃ i j, i ≠ j ∧ z i ≠ 0 ∧ z j ≠ 0 := by
  classical
  obtain ⟨i, hi⟩ := Function.ne_iff.1 z0
  have hi : z i ≠ 0 := by simpa using hi
  by_contra hc
  have zj : ∀ j, j ≠ i → z j = 0 := fun j hj => by_contra fun hz => hc ⟨i, j, hj.symm, hi, hz⟩
  have e : frequency (interRelation p q z) = z i * detuning p q i := by
    rw [frequency_interRelation]
    exact Finset.sum_eq_single i (fun j _ hj => by simp [zj j hj]) (fun h => absurd (Finset.mem_univ i) h)
  have one : (1 : ℝ) ≤ |(z i : ℝ)| := by exact_mod_cast Int.one_le_abs hi
  rw [e, abs_mul] at h
  nlinarith [lo i, abs_nonneg (detuning p q i)]

/-- **THEOREM** (many modes are favoured). Two oscillators, and no pair of their modes is resonant: each is detuned by `δ` or more, and by no more
than `D`. With enough modes, some relation between them, which takes each mode at most once, lowers the free energy more than any one pair can, if
the coupling is the same. -/
theorem many_modes_favoured {T K δ D : ℝ} (hT : 0 < T) (hK : K ≠ 0) (hδ : 0 < δ) {p q : ℕ → Nat.Primes} (lo : ∀ i, δ ≤ |detuning p q i|)
    (hi : ∀ i, |detuning p q i| ≤ D) : ∀ᶠ n : ℕ in atTop, ∃ z : Fin n → ℤ, z ≠ 0 ∧ (∀ i, |z i| ≤ 1) ∧
      ∀ i, freeEnergyDrop T (detuning p q i) K < freeEnergyDrop T (frequency (interRelation (fun j : Fin n => p j) (fun j => q j) z)) K := by
  have t : Tendsto (fun n : ℕ => 2 * n * D / 2 ^ n) atTop (𝓝 0) := by
    have := (tendsto_pow_const_div_const_pow_of_one_lt 1 (one_lt_two (α := ℝ))).const_mul (2 * D)
    rw [mul_zero] at this
    exact this.congr fun n => by rw [pow_one]; ring
  filter_upwards [t.eventually_lt_const hδ, eventually_ge_atTop 1] with n hn h1
  obtain ⟨z, z0, z1, h⟩ := fit_of_bound hi h1
  exact ⟨z, z0, z1, fun i => freeEnergyDrop_lt hT hK ((h.trans_lt hn).trans_le (lo i))⟩

/-- A pair that is detuned by `δ` or more never transfers more than this, however long it is coupled. -/
theorem pair_stuck {K δ ν : ℝ} (hK : K ≠ 0) (hδ : 0 < δ) (h : δ ≤ |ν|) : maxTransfer ν K ≤ maxTransfer δ K := by
  have : δ ^ 2 ≤ ν ^ 2 := by rw [← sq_abs ν]; gcongr
  have K2 : 0 < K ^ 2 := by positivity
  rw [maxTransfer, maxTransfer]
  exact div_le_div_of_nonneg_left K2.le (by positivity) (by nlinarith)

/-- **THEOREM** (complete transfer). Let the coupling get weaker with every mode that a relation joins, by the factor `l`, but not too fast: `1 < 2
l²`. With enough modes some relation between the two still goes over as fully as one likes. -/
theorem transfer_complete {K l D ε : ℝ} (hK : 0 < K) (hl : 0 < l) (hl2 : 1 < 2 * l ^ 2) (hε : 0 < ε) {p q : ℕ → Nat.Primes}
    (hi : ∀ i, |detuning p q i| ≤ D) : ∀ᶠ n : ℕ in atTop, ∃ z : Fin n → ℤ, z ≠ 0 ∧ (∀ i, |z i| ≤ 1) ∧
      ∀ L, K * l ^ (2 * n) ≤ L → 1 - ε ≤ maxTransfer (frequency (interRelation (fun j : Fin n => p j) (fun j => q j) z)) L := by
  have t : Tendsto (fun n : ℕ => (n * D / (K * (2 * l ^ 2) ^ n)) ^ 2) atTop (𝓝 0) := by
    have := ((tendsto_pow_const_div_const_pow_of_one_lt 1 hl2).const_mul (D / K)).pow 2
    rw [mul_zero, zero_pow two_ne_zero] at this
    refine this.congr fun n => ?_
    rw [pow_one]; congr 1; field_simp
  filter_upwards [t.eventually_lt_const hε, eventually_ge_atTop 1] with n hn h1
  obtain ⟨z, z0, z1, h⟩ := fit_of_bound hi h1
  refine ⟨z, z0, z1, fun L hL => ?_⟩
  set ν := frequency (interRelation (fun j : Fin n => p j) (fun j => q j) z)
  have b0 : 0 < K * l ^ (2 * n) := by positivity
  have L0 := b0.trans_le hL
  have r : |ν / 2| / L ≤ n * D / (K * (2 * l ^ 2) ^ n) := by
    have D0 : 0 ≤ D := (abs_nonneg _).trans (hi 0)
    calc |ν / 2| / L ≤ (n * D / 2 ^ n) / (K * l ^ (2 * n)) := by
          have : |ν / 2| ≤ n * D / 2 ^ n := by rw [abs_div, abs_two, div_le_iff₀ two_pos]; exact h.trans_eq (by ring)
          gcongr
      _ = _ := by rw [div_div, mul_pow, ← pow_mul]; congr 1; ring
  have sq : (ν / 2) ^ 2 / L ^ 2 < ε := by
    rw [← sq_abs (ν / 2), ← div_pow]
    exact (pow_le_pow_left₀ (by positivity) r 2).trans_lt hn
  rw [div_lt_iff₀ (by positivity)] at sq
  rw [maxTransfer, le_div_iff₀ (by positivity)]
  nlinarith [mul_nonneg hε.le (sq_nonneg (ν / 2))]

/-! ## A lock that makes itself -/

/-- **How far a lock is from resonance**: the frequency of its relation, less that of its fresh mode. -/
def lockDetuning (L : Lock) : ℝ := frequency L.k - Real.log (L.r.val : ℝ)

theorem lockDetuning_eq (L : Lock) : lockDetuning L = frequency (L.k - single L.r 1) := by
  rw [sub_eq_add_neg, ← neg_one_smul ℤ (single L.r (1 : ℤ)), frequency_add, frequency_smul, frequency_single, lockDetuning]; push_cast; ring

/-- By unique factorisation it is never zero. -/
theorem lockDetuning_ne_zero (L : Lock) : lockDetuning L ≠ 0 := by
  rw [lockDetuning_eq]
  refine frequency_ne_zero fun h => ?_
  have := DFunLike.congr_fun h L.q
  simp [L.moves, L.ne.symm] at this

/-- The energy that the exchange has to find for the wave `J`. -/
def gap (L : Lock) (J : Relation) : ℝ := frequency (L.move J) - frequency J

theorem gap_eq (L : Lock) (J : Relation) : gap L J = (J L.r - J L.q) * lockDetuning L := L.cost J

theorem move_move (L : Lock) (J : Relation) : L.move (L.move J) = J := by
  rw [Lock.move, L.move_r, L.move_q, Lock.move, add_assoc, ← add_smul]; simp

theorem gap_move (L : Lock) (J : Relation) : gap L (L.move J) = -gap L J := by rw [gap, gap, move_move, neg_sub]

/-- The amplitude of the wave `J` at the time `t`, for a whole that starts with the amplitudes `a`. -/
def coupled (L : Lock) (K : ℝ) (a : Relation → ℂ) (J : Relation) (t : ℝ) : ℂ :=
  Complex.exp (-(frequency J * t : ℝ) * Complex.I) * (ampStay (gap L J) K t * a J) +
    Complex.exp (-(frequency (L.move J) * t : ℝ) * Complex.I) * (ampGo (-gap L J) K t * a (L.move J))

/-- **THEOREM** (the whole with one exchange switched on). Couple every wave `J` to the wave that the lock takes it to, with the strength `K`. This
is the motion of the whole, for all of its waves at once: `coupled` starts at `a` and obeys Schrödinger's equation. -/
theorem coupled_motion (L : Lock) {K : ℝ} (hK : K ≠ 0) (a : Relation → ℂ) (J : Relation) (t : ℝ) : coupled L K a J 0 = a J ∧
    HasDerivAt (coupled L K a J) (-Complex.I * (frequency J * coupled L K a J t + K * coupled L K a (L.move J) t)) t := by
  have e : ∀ E : ℝ, HasDerivAt (fun t : ℝ => Complex.exp (-(E * t : ℝ) * Complex.I))
      (Complex.exp (-(E * t : ℝ) * Complex.I) * (-(E : ℝ) * Complex.I)) t := fun E => by
    simpa using (((hasDerivAt_id t).const_mul E).ofReal_comp.neg.mul_const Complex.I).cexp
  obtain ⟨s0, g0, -, -⟩ := motion hK (gap L J) t
  obtain ⟨-, g0', -, -⟩ := motion hK (-gap L J) t
  have s1 := (motion hK (gap L J) t).2.2.1
  have g1 := (motion hK (-gap L J) t).2.2.2
  refine ⟨by simp [coupled, s0, g0'], ?_⟩
  refine HasDerivAt.congr_deriv (f := coupled L K a J)
    (((e _).mul (s1.mul_const (a J))).add ((e _).mul (g1.mul_const (a (L.move J))))) ?_
  have hg : ((-gap L J : ℝ) : ℂ) = frequency J - frequency (L.move J) := by rw [gap]; push_cast; ring
  simp only [coupled, move_move, gap_move, neg_neg]
  rw [hg]
  ring

/-- **THEOREM** (how nearly a lock makes itself). A whole that is the wave `J` goes over to the wave the lock would give it with this probability
at most, and that much is reached: `K²` over `K²` plus the square of half the gap. -/
theorem goes_over (L : Lock) {K : ℝ} (hK : K ≠ 0) {J : Relation} (hJ : L.move J ≠ J) :
    (∀ t, ‖coupled L K (Pi.single J 1) (L.move J) t‖ ^ 2 ≤ maxTransfer (gap L J) K) ∧
      ‖coupled L K (Pi.single J 1) (L.move J) (Real.pi / 2 / halfSplitting (gap L J) K)‖ ^ 2 = maxTransfer (gap L J) K := by
  have h : ∀ t, ‖coupled L K (Pi.single J 1) (L.move J) t‖ = ‖ampGo (gap L J) K t‖ := fun t => by
    have : -((frequency J * t : ℝ) : ℂ) * Complex.I = ((-(frequency J * t) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [coupled, move_move, gap_move, neg_neg, Pi.single_eq_same, Pi.single_eq_of_ne hJ, mul_zero, mul_zero, zero_add, mul_one, norm_mul, this,
      Complex.norm_exp_ofReal_mul_I, one_mul]
  simp only [h]
  exact transfer_le_max hK _

/-- **THEOREM** (it keeps step). What is locked keeps step with the phase that the fresh mode would have had, and the detuning is all that takes it
off. So the lock that makes itself most nearly, the one that costs least and the one that lasts longest are the same one. -/
theorem keeps_step (L : Lock) (t : ℝ) (θ : State) :
    relPhase (flow t + L.act θ) L.k - (flow t + θ) L.r = ((t * lockDetuning L : ℝ) : ModePhase) := by
  have h := L.drifts t θ
  have f : (flow t + θ) L.r = ((t * Real.log (L.r.val : ℝ) : ℝ) : ModePhase) + θ L.r := by
    rw [Pi.add_apply, ← one_smul ℤ (flow t L.r), ← relPhase_single, relPhase_flow, frequency_single]
  rw [f, lockDetuning, mul_sub, AddCircle.coe_sub, ← h]; abel

/-! ## Whole numbers that lie close -/

/-- The whole number `n` as a relation: each prime mode as often as it divides `n`. -/
def ofNat (n : ℕ) : Relation := (n.factorization.comapDomain Subtype.val Subtype.val_injective.injOn).mapRange Int.ofNat rfl

theorem ofNat_apply (n : ℕ) (p : Nat.Primes) : ofNat n p = n.factorization p.val := rfl

theorem frequency_ofNat (n : ℕ) : frequency (ofNat n) = Real.log n := by
  have bij : Set.BijOn (Subtype.val : Nat.Primes → ℕ) (Subtype.val ⁻¹' ↑n.factorization.support) ↑n.factorization.support :=
    ⟨fun p hp => hp, Subtype.val_injective.injOn, fun p hp =>
      ⟨⟨p, Nat.prime_of_mem_primeFactors (by rw [← Nat.support_factorization]; exact Finset.mem_coe.1 hp)⟩, hp, rfl⟩⟩
  rw [Real.log_nat_eq_sum_factorization, ← Finsupp.sum_comapDomain _ _ _ bij, frequency, ofNat]
  exact (Finsupp.sum_mapRange_index (by simp)).trans (Finsupp.sum_congr fun p _ => by simp; rfl)

/-- The relation between a whole number and the next: the modes of `n + 1` against the modes of `n`. -/
def near (n : ℕ) : Relation := ofNat (n + 1) - ofNat n

/-- **THEOREM** (neighbours are near resonances). The relation between `n` and `n + 1` is detuned by less than `1 / n`, and never by nothing. No
mode is on both sides of it. -/
theorem neighbours {n : ℕ} (hn : 0 < n) : 0 < frequency (near n) ∧ frequency (near n) ≤ 1 / n ∧ ∀ p, ofNat n p = 0 ∨ ofNat (n + 1) p = 0 := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have e : frequency (near n) = Real.log (1 + 1 / n) := by
    have : frequency (near n) = Real.log ((n + 1 : ℕ) : ℝ) - Real.log n := by
      rw [near, sub_eq_add_neg, frequency_add, ← neg_one_zsmul, frequency_smul, frequency_ofNat, frequency_ofNat]; push_cast; ring
    rw [this, ← Real.log_div (by positivity) n0.ne']
    congr 1; push_cast; field_simp
  refine ⟨?_, ?_, fun p => ?_⟩
  · rw [e]; exact Real.log_pos (by linarith [one_div_pos.2 n0])
  · rw [e]; linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + 1 / n by positivity)]
  · by_cases h : p.val ∣ n
    · right
      rw [ofNat_apply, Nat.factorization_eq_zero_of_not_dvd fun h' => p.2.one_lt.ne' (Nat.dvd_one.1 ((Nat.dvd_add_right h).1 h'))]; rfl
    · left; rw [ofNat_apply, Nat.factorization_eq_zero_of_not_dvd h]; rfl

/-- **THEOREM** (pairs are rare among neighbours). If `n` and `n + 1` are each a power of one prime, so that the relation between them joins two
modes only, one of them is a power of `2`. So up to `N` there are at most about `2 log₂ N` such, out of `N`. -/
theorem pairs_are_rare {n : ℕ} (h : IsPrimePow n) (h' : IsPrimePow (n + 1)) : ∃ k, n = 2 ^ k ∨ n + 1 = 2 ^ k := by
  have two : ∀ {m : ℕ}, IsPrimePow m → 2 ∣ m → ∃ k, m = 2 ^ k := fun {m} hm d => by
    obtain ⟨p, k, hp, -, rfl⟩ := (isPrimePow_nat_iff m).1 hm
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1 (Nat.prime_two.dvd_of_dvd_pow d)
    exact ⟨k, by rw [this]⟩
  rcases Nat.even_or_odd n with e | o
  · obtain ⟨k, hk⟩ := two h e.two_dvd; exact ⟨k, .inl hk⟩
  · obtain ⟨k, hk⟩ := two h' o.add_one.two_dvd; exact ⟨k, .inr hk⟩

/-! ## Which locks make themselves -/

/-- **The coupling of a relation**, when each mode `p` is coupled by itself with the strength `p ^ (-s)` and what moves many quanta takes the product. -/
def strength (g s : ℝ) (k : Relation) : ℝ := g * (height k : ℝ) ^ (-s)

theorem strength_sq (g s : ℝ) (k : Relation) : strength g s k ^ 2 = g ^ 2 * (height k : ℝ) ^ (-(2 * s)) := by
  rw [strength, mul_pow, ← Real.rpow_natCast (_ ^ (-s)), ← Real.rpow_mul (Nat.cast_nonneg _)]; congr 2; push_cast; ring

/-- **Where two relations fit**: the modes that one gives and the other takes, multiplied together, once for each quantum. -/
def fit (k l : Relation) : ℕ := ∏ p ∈ k.support ∪ l.support, p.val ^ (((k p).natAbs + (l p).natAbs - (k p + l p).natAbs) / 2)

/-- **THEOREM** (what fits drops out). Join two relations. What one gives and the other takes is no longer moved, so the height of the join is less
than the two heights multiplied, by the square of the fit. -/
theorem height_join (k l : Relation) : height (k + l) * fit k l ^ 2 = height k * height l := by
  have on : ∀ {j : Relation}, j.support ⊆ k.support ∪ l.support → height j = ∏ p ∈ k.support ∪ l.support, p.val ^ (j p).natAbs := fun {j} h =>
    Finsupp.prod_of_support_subset _ h _ (by simp)
  rw [on Finsupp.support_add, on Finset.subset_union_left, on Finset.subset_union_right, fit, ← Finset.prod_pow, ← Finset.prod_mul_distrib,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p _ => ?_
  rw [← pow_mul, ← pow_add, ← pow_add, Finsupp.add_apply]
  congr 1; omega

/-- **THEOREM** (the better they fit, the stronger the join). The coupling of a join is that of its two parts, times the fit to the power `2 s`. At
the fold that is the fit itself. -/
theorem strength_join (s : ℝ) (k l : Relation) : strength 1 s (k + l) = strength 1 s k * strength 1 s l * (fit k l : ℝ) ^ (2 * s) := by
  have F0 : (0 : ℝ) < fit k l := by exact_mod_cast (Finset.prod_pos fun p _ => pow_pos p.2.pos _ : 0 < fit k l)
  have H0 : ∀ j, (0 : ℝ) < height j := fun j => by exact_mod_cast height_pos j
  have h : (height (k + l) : ℝ) * (fit k l : ℝ) ^ (2 : ℝ) = height k * height l := by rw [Real.rpow_two]; exact_mod_cast height_join k l
  simp only [strength, one_mul]
  rw [← Real.mul_rpow (H0 k).le (H0 l).le, ← h, Real.mul_rpow (H0 _).le (by positivity), ← Real.rpow_mul F0.le, mul_assoc, ← Real.rpow_add F0]
  ring_nf; simp

/-- **THEOREM** (above the fold they run out). Let the coupling fall faster than one over the root of the height. Then for any `ε`, only finitely
many of all the relations ever go over by as much as `ε`. -/
theorem locks_run_out {g s ε : ℝ} (hs : 1 / 2 < s) (hε : 0 < ε) :
    {k : Relation | k ≠ 0 ∧ ε ≤ maxTransfer (frequency k) (strength g s k)}.Finite := by
  have e : 0 < 2 * s - 1 := by linarith
  refine (finite_height ⌈(16 * g ^ 2 / ε) ^ (2 * s - 1)⁻¹⌉₊).subset fun k ⟨hk, h⟩ => ?_
  have H0 : (0 : ℝ) < height k := by exact_mod_cast height_pos k
  have d := detuned_at_least hk
  have ν0 := frequency_ne_zero hk
  rw [maxTransfer, le_div_iff₀ (by positivity), strength_sq] at h
  have h1 : ε * frequency k ^ 2 ≤ 4 * (g ^ 2 * (height k : ℝ) ^ (-(2 * s))) := by
    nlinarith [mul_nonneg hε.le (by positivity : 0 ≤ g ^ 2 * (height k : ℝ) ^ (-(2 * s)))]
  have h2 : (height k : ℝ) ^ (2 * s - 1) ≤ 16 * g ^ 2 / ε := by
    rw [le_div_iff₀ hε]
    have p : (height k : ℝ) ^ (2 * s - 1) * (height k : ℝ) ^ (-(2 * s)) * height k = 1 := by
      rw [← Real.rpow_add H0]; nth_rw 2 [← Real.rpow_one (height k : ℝ)]; rw [← Real.rpow_add H0]; ring_nf; exact Real.rpow_zero _
    have P : 0 < (height k : ℝ) ^ (2 * s - 1) := by positivity
    calc _ ≤ (height k : ℝ) ^ (2 * s - 1) * ε * (4 * frequency k ^ 2 * height k) := le_mul_of_one_le_right (by positivity) d
      _ = 4 * ((height k : ℝ) ^ (2 * s - 1) * height k) * (ε * frequency k ^ 2) := by ring
      _ ≤ 4 * ((height k : ℝ) ^ (2 * s - 1) * height k) * (4 * (g ^ 2 * (height k : ℝ) ^ (-(2 * s)))) := by gcongr
      _ = 16 * g ^ 2 * ((height k : ℝ) ^ (2 * s - 1) * (height k : ℝ) ^ (-(2 * s)) * height k) := by ring
      _ = _ := by rw [p, mul_one]
  have h3 := Real.rpow_le_rpow (by positivity) h2 (inv_pos.2 e).le
  rw [← Real.rpow_mul H0.le, mul_inv_cancel₀ e.ne', Real.rpow_one] at h3
  exact_mod_cast h3.trans (Nat.le_ceil _)

theorem ofNat_prime (r : Nat.Primes) : ofNat r.val = single r 1 := by
  ext p
  rw [ofNat_apply, r.2.factorization, single_apply, single_apply]
  by_cases e : r = p
  · rw [ite_eq_left e, ite_eq_left (congrArg Subtype.val e)]; rfl
  · rw [ite_eq_right e, ite_eq_right fun h => e (Subtype.ext h)]; rfl

/-- Beyond any size there is a lock whose fresh mode is a prime `r`, and whose relation is the next whole number, `r + 1`. -/
theorem next_lock (N : ℕ) : ∃ L : Lock, N < L.r.val ∧ L.k - single L.r 1 = near L.r.val := by
  obtain ⟨r, h, m⟩ : ∃ r : Nat.Primes, N < r.val ∧ r.val % 4 = 1 := by
    obtain ⟨r, hr, h, m⟩ := Nat.exists_prime_gt_modEq_one (k := 4) N (by norm_num)
    exact ⟨⟨r, hr⟩, h, m⟩
  have two : (r.val + 1).factorization 2 = 1 := by
    obtain ⟨c, hc⟩ : ∃ c, r.val + 1 = 2 * c := ⟨(r.val + 1) / 2, by omega⟩
    rw [hc, Nat.factorization_mul (by norm_num) (by omega), Finsupp.add_apply, Nat.prime_two.factorization_self,
      Nat.factorization_eq_zero_of_not_dvd (by omega)]
  refine ⟨⟨ofNat (r.val + 1), ⟨2, Nat.prime_two⟩, r, congrArg Int.ofNat two, ?_⟩, h, ?_⟩
  · exact ((neighbours r.2.pos).2.2 r).resolve_left (by rw [ofNat_prime]; simp)
  · change ofNat (r.val + 1) - single r 1 = ofNat (r.val + 1) - ofNat r.val
    rw [ofNat_prime]

theorem height_near {n : ℕ} (hn : 0 < n) : height (near n) = (n + 1) * n := by
  have one : ∀ {m : ℕ}, 0 < m → height (ofNat m) = m := fun {m} hm => by
    have h1 : (0 : ℝ) < height (ofNat m) := by exact_mod_cast height_pos _
    have : Real.log (height (ofNat m)) = Real.log m := by
      rw [← frequency_ofNat m, height, Finsupp.prod, Nat.cast_prod, Real.log_prod fun p _ => by exact_mod_cast (pow_pos p.2.pos _).ne', frequency,
        Finsupp.sum]
      exact Finset.sum_congr rfl fun p _ => by rw [Nat.cast_pow, Real.log_pow, ofNat_apply]; simp
    exact_mod_cast Real.log_injOn_pos h1 (show (0 : ℝ) < m by exact_mod_cast hm) this
  have dis : Disjoint (ofNat (n + 1)).support (-ofNat n).support := by
    rw [Finset.disjoint_left]
    intro p h h'
    rw [Finsupp.support_neg] at h'
    exact ((neighbours hn).2.2 p).elim (Finsupp.mem_support_iff.1 h') (Finsupp.mem_support_iff.1 h)
  have neg : height (-ofNat n) = height (ofNat n) := by simp [height, Finsupp.prod]
  rw [near, sub_eq_add_neg, height, Finsupp.prod_add_index_of_disjoint dis]
  change height _ * height _ = _
  rw [neg, one n.succ_pos, one hn]

/-- **THEOREM** (locks that make themselves). Let the coupling fall no faster than one over the root of the height. Beyond any size there is a lock
that moves a quantum with this probability: `2 g²` over `2 g²` plus a term that is one at the fold, and that goes to zero below it. -/
theorem makes_itself {g s : ℝ} (hg : g ≠ 0) (N : ℕ) : ∃ L : Lock, N < L.r.val ∧ ∀ J, |J L.r - J L.q| = 1 →
    2 * g ^ 2 / (2 * g ^ 2 + (((L.r.val + 1) * L.r.val : ℕ) : ℝ) ^ (2 * s - 1)) ≤ maxTransfer (gap L J) (strength g s (L.k - single L.r 1)) := by
  obtain ⟨L, hN, hL⟩ := next_lock N
  refine ⟨L, hN, fun J hJ => ?_⟩
  obtain ⟨ν0, ν1, -⟩ := neighbours L.r.2.pos
  have r1 : (1 : ℝ) ≤ L.r.val := by exact_mod_cast L.r.2.pos
  have sq : gap L J ^ 2 ≤ (1 / L.r.val) ^ 2 := by
    rw [gap_eq, ← sq_abs, abs_mul, show |((J L.r : ℝ) - J L.q)| = 1 by exact_mod_cast hJ, one_mul, lockDetuning_eq, hL, abs_of_pos ν0]
    exact pow_le_pow_left₀ ν0.le ν1 2
  rw [maxTransfer, strength_sq, hL, height_near L.r.2.pos]
  set H : ℝ := (((L.r.val + 1) * L.r.val : ℕ) : ℝ) with hH
  have H0 : 0 < H := by rw [hH]; push_cast; positivity
  have split : H ^ (2 * s - 1) = H ^ (2 * s) / H := by rw [Real.rpow_sub H0, Real.rpow_one]
  have inv : H ^ (-(2 * s)) = (H ^ (2 * s))⁻¹ := Real.rpow_neg H0.le _
  have P : 0 < H ^ (2 * s) := by positivity
  have small : gap L J ^ 2 ≤ 2 / H := by
    refine sq.trans ?_
    rw [div_pow, one_pow, div_le_div_iff₀ (by positivity) H0, hH]; push_cast; nlinarith
  rw [split, inv, div_le_div_iff₀ (by positivity) (by positivity)]
  have : (gap L J / 2) ^ 2 * (2 * g ^ 2) ≤ g ^ 2 * (H ^ (2 * s))⁻¹ * (H ^ (2 * s) / H) := by
    rw [show g ^ 2 * (H ^ (2 * s))⁻¹ * (H ^ (2 * s) / H) = g ^ 2 * (2 / H) / 2 by field_simp]
    nlinarith [mul_le_mul_of_nonneg_left small (sq_nonneg g)]
  nlinarith

/-- **THEOREM** (the fold is where locks stop running out). At the fold itself, beyond any size there is a lock that goes over by a set amount, and
below the fold there is one that goes over as fully as one likes. -/
theorem locks_never_run_out {g s : ℝ} (hg : g ≠ 0) (N : ℕ) :
    (s = 1 / 2 → ∃ L : Lock, N < L.r.val ∧ ∀ J, |J L.r - J L.q| = 1 →
      2 * g ^ 2 / (2 * g ^ 2 + 1) ≤ maxTransfer (gap L J) (strength g s (L.k - single L.r 1))) ∧
    (s < 1 / 2 → ∀ ε > 0, ∃ L : Lock, N < L.r.val ∧ ∀ J, |J L.r - J L.q| = 1 →
      1 - ε ≤ maxTransfer (gap L J) (strength g s (L.k - single L.r 1))) := by
  refine ⟨fun hs => ?_, fun hs ε hε => ?_⟩
  · obtain ⟨L, h, b⟩ := makes_itself (s := s) hg N
    refine ⟨L, h, fun J hJ => (b J hJ).trans' ?_⟩
    rw [hs, show (2 : ℝ) * (1 / 2) - 1 = 0 by norm_num, Real.rpow_zero]
  · have t : Tendsto (fun x : ℝ => x ^ (2 * s - 1)) atTop (𝓝 0) := by
      have := tendsto_rpow_neg_atTop (show 0 < 1 - 2 * s by linarith)
      simpa only [neg_sub] using this
    obtain ⟨M, hM⟩ := (t.eventually_lt_const (by positivity : 0 < 2 * g ^ 2 * ε)).exists_forall_of_atTop
    obtain ⟨L, h, b⟩ := makes_itself (s := s) hg (max N ⌈M⌉₊)
    refine ⟨L, (le_max_left _ _).trans_lt h, fun J hJ => (b J hJ).trans' ?_⟩
    have big : M ≤ (((L.r.val + 1) * L.r.val : ℕ) : ℝ) :=
      (Nat.le_ceil M).trans (by exact_mod_cast ((le_max_right _ _).trans h.le).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))
    have x := hM _ big
    have x0 : 0 ≤ (((L.r.val + 1) * L.r.val : ℕ) : ℝ) ^ (2 * s - 1) := by positivity
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_nonneg hε.le x0]

/-! ## There are such oscillators -/

/-- **THEOREM** (there are such). Two oscillators in the whole, each with modes without end and none in common, where every pair is detuned by `log
2` or more. -/
theorem exists_two : ∃ p q : ℕ → Nat.Primes, Function.Injective (Sum.elim p q) ∧ ∀ i, Real.log 2 ≤ |detuning p q i| ∧
    |detuning p q i| ≤ Real.log 4 := by
  have next : ∀ a : Nat.Primes, ∃ b : Nat.Primes, 2 * a.val < b.val ∧ b.val ≤ 4 * a.val := fun a => by
    obtain ⟨b, hb, h1, h2⟩ := Nat.exists_prime_lt_and_le_two_mul (2 * a.val) (by have := a.2.pos; omega)
    exact ⟨⟨b, hb⟩, h1, by dsimp only; omega⟩
  choose g g1 g2 using next
  let s : ℕ → Nat.Primes := fun n => g^[n] ⟨2, Nat.prime_two⟩
  have step : ∀ n, s (n + 1) = g (s n) := fun n => Function.iterate_succ_apply' g n _
  have mono : StrictMono fun n => (s n).val := strictMono_nat_of_lt_succ fun n => by
    rw [step]; have := g1 (s n); have := (s n).2.pos; omega
  have inj : ∀ {m n}, s m = s n → m = n := fun h => mono.injective (congrArg Subtype.val h)
  refine ⟨fun i => s (2 * i), fun i => s (2 * i + 1), ?_, fun i => ?_⟩
  · rintro (a | a) (b | b) h <;> simp only [Sum.elim_inl, Sum.elim_inr] at h <;> have := inj h
    · rw [show a = b by omega]
    · omega
    · omega
    · rw [show a = b by omega]
  · have a0 : (0 : ℝ) < (s (2 * i)).val := by exact_mod_cast (s (2 * i)).2.pos
    have b0 : (0 : ℝ) < (s (2 * i + 1)).val := by exact_mod_cast (s (2 * i + 1)).2.pos
    have h1 : (2 : ℝ) * (s (2 * i)).val ≤ (s (2 * i + 1)).val := by rw [step]; exact_mod_cast (g1 (s (2 * i))).le
    have h2 : ((s (2 * i + 1)).val : ℝ) ≤ 4 * (s (2 * i)).val := by rw [step]; exact_mod_cast g2 (s (2 * i))
    have l1 : Real.log 2 ≤ detuning (fun i => s (2 * i)) (fun i => s (2 * i + 1)) i := by
      rw [detuning, ← Real.log_div b0.ne' a0.ne']; exact Real.log_le_log two_pos ((le_div_iff₀ a0).2 h1)
    have l2 : detuning (fun i => s (2 * i)) (fun i => s (2 * i + 1)) i ≤ Real.log 4 := by
      rw [detuning, ← Real.log_div b0.ne' a0.ne']; exact Real.log_le_log (div_pos b0 a0) ((div_le_iff₀ a0).2 h2)
    rw [abs_of_nonneg ((Real.log_nonneg one_le_two).trans l1)]
    exact ⟨l1, l2⟩

end

end DimensionalUnification.CoupledOscillators

#print axioms DimensionalUnification.Hysteresis.detunings_cancel
#print axioms DimensionalUnification.CoupledOscillators.exists_small_detuning
#print axioms DimensionalUnification.CoupledOscillators.small_detuning_needs_many
#print axioms DimensionalUnification.CoupledOscillators.no_part_shows
#print axioms DimensionalUnification.CoupledOscillators.levels
#print axioms DimensionalUnification.CoupledOscillators.freeEnergyDrop_lt
#print axioms DimensionalUnification.CoupledOscillators.motion
#print axioms DimensionalUnification.CoupledOscillators.transfer_le_max
#print axioms DimensionalUnification.CoupledOscillators.more_than_one_pair
#print axioms DimensionalUnification.CoupledOscillators.many_modes_favoured
#print axioms DimensionalUnification.CoupledOscillators.transfer_complete
#print axioms DimensionalUnification.CoupledOscillators.neighbours
#print axioms DimensionalUnification.CoupledOscillators.pairs_are_rare
#print axioms DimensionalUnification.CoupledOscillators.exists_two
#print axioms DimensionalUnification.CoupledOscillators.coupled_motion
#print axioms DimensionalUnification.CoupledOscillators.strength_join
#print axioms DimensionalUnification.CoupledOscillators.locks_run_out
#print axioms DimensionalUnification.CoupledOscillators.locks_never_run_out
