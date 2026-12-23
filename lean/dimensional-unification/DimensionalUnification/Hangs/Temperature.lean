import DimensionalUnification.Hangs.Record
import DimensionalUnification.Hangs.WholeCells
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.EulerProduct.Basic

/-!
# The whole has a temperature of its own, and a horizon is at it

`Levels`: the most that the whole can hold at the energy `E` is `E`, counted in the whole's unit, where the level `n` has the energy
`log n`. At a horizon energy is counted in units of its temperature. The two units agree, because the whole has only one temperature
at which it can hold any amount, and a horizon can take in any amount without its temperature changing.

**The whole's own temperature.** A thermal state of the whole at inverse temperature `β` gives the level `n` the weight
`e^{-β log n} = n^{-β}`, so its partition function is `ζ(β)`.
* `hot_iff`: there is such a state exactly when `β > 1`. Nothing is hotter than `β = 1`.
* `energy_unbounded`: as `β` comes down to `1`, the energy it holds grows past every bound. `own_temperature`: and that is the only way.
* `holds_its_energy`: the entropy it holds is then its energy, the most there is.
* `finite_part_any_heat`: **the infinite whole is needed.** Any finite set of primes has a thermal state at every temperature, so it
  has none of its own.
* `horizon_out_of_reach`: with energy `E` one can touch only the primes up to `e^E` (`Record`). As the whole comes to its own temperature,
  the share of it with nothing excited above that reach goes to zero, for **every** `E`. Away from it, it never is (`within_pos`).

**The unit at a horizon.** Let heat be `c` times the whole's energy, with `c` unknown.
* `anySize_iff`: a horizon that takes in any amount, as close as we like to one temperature `kT`, has `c = kT`. The unit is not a choice.
* `Spacetime.einstein_iff_most`: let the energy that crosses never be negative. Then `η × area` is, at every horizon, the most that the
  prime whole can hold at the energy that crosses, **exactly when** Einstein's equation holds.

**The least that is wasted.** Let the whole start in its thermal state at `β₀`, and let a crossing leave it in any other state. The heat is
`β₀` times the energy gained. What is not gained as entropy is wasted.
* `entropy_le`: no state holds more than `β E + log ζ(β)`, for any `β > 1`.
* `least_waste`, `least_waste_reached`: for large crossings the share wasted is at least `1 - 1/β₀`, whatever the state after, and that is
  reached. `as_little_as_we_like`: near the whole's own temperature it goes to nothing.
* `no_matter_away`: **gravity needs the whole's own temperature.** Let a horizon be a view of the whole at some fixed `β₀ > 1`, and let
  area count what is registered, nearly. If Einstein's equation holds, no heat crosses that horizon. This does not take `AnySize`.

`β = 1` is where the whole's phases change (Bost and Connes 1995): the first fold of the programme. So a horizon sits at the first fold.
In string theory a temperature of this kind is called Hagedorn's.

**What is taken.** That a horizon's area is the most the whole can hold: the premise "spacetime is read from the whole" made exact, and as
strong as the equation. That a horizon is a view of the whole in a thermal state, with crossings of every size at one temperature. In
`no_matter_away`, that a crossing registers no more than the entropy the whole gains. At `β = 1` itself there is no thermal state, only
the approach to it. A field has the same trouble at a horizon, where its entropy is infinite.

**Not shown.** That a horizon wastes the least it can, or that a given record is held in the modes out of reach.
-/

namespace DimensionalUnification.Temperature

open Filter Topology DimensionalUnification.Levels DimensionalUnification.Record

noncomputable section

/-- The weight of the level `n` at inverse temperature `β`. -/
def weight (β : ℝ) (n : ℕ) : ℝ := (n : ℝ) ^ (-β)

theorem weight_eq (β : ℝ) {n : ℕ} (hn : 0 < n) : weight β n = Real.exp (-β * Real.log n) := by
  rw [weight, Real.rpow_def_of_pos (Nat.cast_pos.mpr hn), mul_comm]

theorem weight_nonneg (β : ℝ) (n : ℕ) : 0 ≤ weight β n := Real.rpow_nonneg (Nat.cast_nonneg n) _

theorem weight_one (β : ℝ) : weight β 1 = 1 := by simp [weight]

/-- **The whole has a thermal state exactly when `β > 1`.** -/
theorem hot_iff {β : ℝ} : Summable (weight β) ↔ 1 < β := by
  unfold weight
  rw [Real.summable_nat_rpow, neg_lt_neg_iff]

/-- The partition function. -/
def partition (β : ℝ) : ℝ := ∑' n, weight β n

/-- The mean energy. -/
def energy (β : ℝ) : ℝ := (∑' n : ℕ, weight β n * Real.log n) / partition β

/-- The entropy. -/
def entropy (β : ℝ) : ℝ := -∑' n : ℕ, weight β n / partition β * Real.log (weight β n / partition β)

variable {β : ℝ}

theorem one_le_partition (h : 1 < β) : 1 ≤ partition β :=
  (weight_one β).symm.le.trans ((hot_iff.2 h).le_tsum 1 fun n _ => weight_nonneg β n)

theorem term_nonneg (β : ℝ) (n : ℕ) : 0 ≤ weight β n * Real.log n :=
  mul_nonneg (weight_nonneg β n) (Real.log_natCast_nonneg n)

theorem summable_energy (h : 1 < β) : Summable fun n : ℕ => weight β n * Real.log n := by
  have he : 0 < (β - 1) / 2 := by linarith
  refine Summable.of_nonneg_of_le (term_nonneg β) (fun n => ?_)
    ((hot_iff.2 (show 1 < β - (β - 1) / 2 by linarith)).div_const ((β - 1) / 2))
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using div_nonneg (weight_nonneg _ _) he.le
  · refine (mul_le_mul_of_nonneg_left (Real.log_le_rpow_div n.cast_nonneg he) (weight_nonneg β n)).trans_eq ?_
    rw [weight, weight, ← mul_div_assoc, ← Real.rpow_add (Nat.cast_pos.mpr hn)]
    congr 2
    ring

theorem energy_nonneg (β : ℝ) : 0 ≤ energy β :=
  div_nonneg (tsum_nonneg (term_nonneg β)) (tsum_nonneg (weight_nonneg β))

/-- The first law, exactly. -/
theorem entropy_eq (h : 1 < β) : entropy β = β * energy β + Real.log (partition β) := by
  have hZ : 0 < partition β := one_pos.trans_le (one_le_partition h)
  have e : ∀ n : ℕ, weight β n / partition β * Real.log (weight β n / partition β) =
      -(β / partition β) * (weight β n * Real.log n) + -(Real.log (partition β) / partition β) * weight β n := fun n => by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have : weight β 0 = 0 := by simp [weight, Real.zero_rpow (show -β ≠ 0 by linarith)]
      simp [this]
    · have hw : 0 < weight β n := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _
      rw [Real.log_div hw.ne' hZ.ne', weight_eq β hn, Real.log_exp]
      ring
  rw [entropy, tsum_congr e, ((summable_energy h).mul_left _).tsum_add ((hot_iff.2 h).mul_left _), tsum_mul_left, tsum_mul_left]
  change -(-(β / partition β) * _ + -(Real.log (partition β) / partition β) * partition β) = _
  rw [energy]
  field_simp
  ring

/-- The levels up to the energy `M` weigh little. -/
theorem low_le (h : 1 < β) {M : ℝ} (hM : 0 ≤ M) : ∑ n ∈ states M, weight β n ≤ 1 + M := by
  have h1 : ∑ n ∈ states M, weight β n ≤ ∑ n ∈ states M, ((n : ℝ))⁻¹ := Finset.sum_le_sum fun n hn => by
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (mem_states.1 hn).1
    rw [weight, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  have h2 := harmonic_le_one_add_log ⌊Real.exp M⌋₊
  rw [harmonic_eq_sum_Icc] at h2
  push_cast at h2
  have h3 := most_le hM
  rw [most, card_states] at h3
  exact h1.trans (h2.trans (by linarith))

/-- The energy keeps up with the partition function. -/
theorem partition_le (h : 1 < β) : (partition β - 2) / 4 ≤ energy β := by
  have hZ : 0 < partition β := one_pos.trans_le (one_le_partition h)
  rcases le_or_gt (partition β) 2 with h2 | h2
  · linarith [energy_nonneg β]
  set M := partition β / 2 - 1 with hM
  have hM0 : 0 ≤ M := by linarith
  have ind : HasSum (fun n => if n ∈ states M then weight β n else 0) (∑ n ∈ states M, weight β n) := by
    have h0 : HasSum (fun n => if n ∈ states M then weight β n else 0)
        (∑ n ∈ states M, if n ∈ states M then weight β n else 0) := hasSum_sum_of_ne_finset_zero fun n hn => by simp [hn]
    rwa [Finset.sum_congr rfl fun n hn => ite_eq_left hn] at h0
  have key : M * partition β - M * ∑ n ∈ states M, weight β n ≤ ∑' n : ℕ, weight β n * Real.log n := by
    refine hasSum_le (fun n => ?_) (((hot_iff.2 h).hasSum.mul_left M).sub (ind.mul_left M)) (summable_energy h).hasSum
    by_cases hn : n ∈ states M
    · simpa [hn] using term_nonneg β n
    · rcases Nat.eq_zero_or_pos n with rfl | hpos
      · have : weight β 0 = 0 := by simp [weight, Real.zero_rpow (show -β ≠ 0 by linarith)]
        simp [this]
      · have : M < Real.log n := not_le.1 fun hle => hn (mem_states.2 ⟨hpos, hle⟩)
        simp only [hn, ite_false, mul_zero, sub_zero]
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left this.le (weight_nonneg β n)
  have low := mul_le_mul_of_nonneg_left (low_le h hM0) hM0
  rw [energy, le_div_iff₀ hZ]
  nlinarith

theorem partition_unbounded : Tendsto partition (𝓝[>] 1) atTop := by
  refine tendsto_atTop.2 fun B => ?_
  have h1 : Tendsto (fun N => ∑ n ∈ Finset.range N, weight 1 n) atTop atTop :=
    (not_summable_iff_tendsto_nat_atTop_of_nonneg (weight_nonneg 1)).1 fun h => lt_irrefl _ (hot_iff.1 h)
  obtain ⟨N, hN⟩ := (h1.eventually_gt_atTop B).exists
  have hc : ContinuousAt (fun β => ∑ n ∈ Finset.range N, weight β n) 1 := by
    refine tendsto_finsetSum _ fun n _ => ?_
    exact (Real.continuousAt_const_rpow' (a := (n : ℝ)) (b := -1) (by norm_num)).comp (f := fun β : ℝ => -β) continuousAt_neg
  filter_upwards [nhdsWithin_le_nhds (hc.eventually (lt_mem_nhds hN)), self_mem_nhdsWithin] with β hβ h
  exact hβ.le.trans ((hot_iff.2 h).sum_le_tsum _ fun n _ => weight_nonneg β n)

/-- **Close to its own temperature the whole holds any amount.** -/
theorem energy_unbounded : Tendsto energy (𝓝[>] 1) atTop := by
  refine tendsto_atTop_mono' _ (eventually_of_mem self_mem_nhdsWithin fun β h => partition_le h) ?_
  exact (tendsto_atTop_add_const_right _ (-2) partition_unbounded).atTop_div_const (by norm_num)

/-- Away from it there is a bound. -/
theorem energy_le {b : ℝ} (hb : 1 < b) (h : b ≤ β) : energy β ≤ ∑' n : ℕ, weight b n * Real.log n := by
  have h1 := hb.trans_le h
  refine (div_le_self (tsum_nonneg (term_nonneg β)) (one_le_partition h1)).trans
    ((summable_energy h1).tsum_le_tsum (fun n => ?_) (summable_energy hb))
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by linarith))
      (Real.log_natCast_nonneg n)

/-- **The whole's own temperature.** If it holds more than any bound, `β` goes to `1`. -/
theorem own_temperature {ι : Type*} {l : Filter ι} {β : ι → ℝ} (h : ∀ᶠ i in l, 1 < β i)
    (hU : Tendsto (fun i => energy (β i)) l atTop) : Tendsto β l (𝓝 1) := by
  refine tendsto_order.2 ⟨fun a ha => h.mono fun i hi => ha.trans hi, fun b hb => ?_⟩
  filter_upwards [hU.eventually_gt_atTop (∑' n : ℕ, weight b n * Real.log n)] with i hi
  exact not_le.1 fun hle => absurd (energy_le hb hle) (not_le.2 hi)

/-- **It then holds its energy as entropy**, which is the most there is. -/
theorem holds_its_energy : Tendsto (fun β => entropy β / energy β) (𝓝[>] 1) (𝓝 1) := by
  have hlog : Tendsto (fun β => 8 * (Real.log (partition β) / partition β)) (𝓝[>] 1) (𝓝 0) := by
    have := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp partition_unbounded).const_mul 8
    simpa using this
  have hsmall : Tendsto (fun β => Real.log (partition β) / energy β) (𝓝[>] 1) (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ hlog
    · filter_upwards [self_mem_nhdsWithin] with β h
      exact div_nonneg (Real.log_nonneg (one_le_partition h)) (energy_nonneg β)
    · filter_upwards [self_mem_nhdsWithin, partition_unbounded.eventually_ge_atTop 4] with β h h4
      have hU : partition β / 8 ≤ energy β := by linarith [partition_le h]
      rw [show 8 * (Real.log (partition β) / partition β) = Real.log (partition β) / (partition β / 8) by field_simp]
      exact div_le_div_of_nonneg_left (Real.log_nonneg (by linarith)) (by linarith) hU
  have hid : Tendsto (fun β : ℝ => β) (𝓝[>] 1) (𝓝 1) := nhdsWithin_le_nhds
  have := hid.add hsmall
  rw [add_zero] at this
  refine this.congr' ?_
  filter_upwards [self_mem_nhdsWithin, energy_unbounded.eventually_gt_atTop 0] with β h hU
  rw [entropy_eq h, add_div, mul_div_cancel_right₀ _ hU.ne']

/-- **A finite part of the whole has no temperature of its own.** It has a thermal state at every one. -/
theorem finite_part_any_heat (S : Finset ℕ) (h : 0 < β) : Summable fun n : Nat.factoredNumbers S => weight β n := by
  let f : ℕ →* ℝ :=
    { toFun := weight β
      map_one' := weight_one β
      map_mul' := fun m n => by simp only [weight, Nat.cast_mul, Real.mul_rpow m.cast_nonneg n.cast_nonneg] }
  have hf : ∀ {p : ℕ}, p.Prime → ‖f p‖ < 1 := fun {p} hp => by
    change ‖weight β p‖ < 1
    rw [Real.norm_of_nonneg (weight_nonneg β p)]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (by linarith)
  have key := (EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_geometric (f := f) hf S).1
  exact Summable.of_norm key

/-! ## Out of reach -/

/-- The primes in the reach of `E`, as whole numbers. -/
def primesTo (E : ℝ) : Finset ℕ := (reach E).map ⟨Subtype.val, Subtype.val_injective⟩

/-- The share of the thermal state at `β` that is within the reach of `E`: levels made of primes in reach only. -/
def within (E β : ℝ) : ℝ := (∑' n : Nat.factoredNumbers (primesTo E), weight β n) / partition β

theorem within_nonneg (E β : ℝ) : 0 ≤ within E β :=
  div_nonneg (tsum_nonneg fun _ => weight_nonneg β _) (tsum_nonneg (weight_nonneg β))

/-- Away from its own temperature, a part of the state is within reach. -/
theorem within_pos (E : ℝ) (h : 1 < β) : 0 < within E β := by
  refine div_pos ?_ (one_pos.trans_le (one_le_partition h))
  have h1 : (1 : ℕ) ∈ Nat.factoredNumbers (primesTo E) := ⟨one_ne_zero, by simp⟩
  have := (finite_part_any_heat (primesTo E) (one_pos.trans h)).le_tsum ⟨1, h1⟩ fun n _ => weight_nonneg β n
  exact one_pos.trans_le ((weight_one β).symm.le.trans this)

/-- **THEOREM** (at its own temperature the whole is beyond every reach). -/
theorem horizon_out_of_reach (E : ℝ) : Tendsto (within E) (𝓝[>] 1) (𝓝 0) := by
  have bound := (tendsto_const_nhds (x := ∑' n : Nat.factoredNumbers (primesTo E), weight 1 n)).div_atTop partition_unbounded
  refine squeeze_zero' (.of_forall (within_nonneg E)) ?_ bound
  filter_upwards [self_mem_nhdsWithin] with β (h : 1 < β)
  refine div_le_div_of_nonneg_right ?_ (tsum_nonneg (weight_nonneg β))
  refine (finite_part_any_heat _ (one_pos.trans h)).tsum_le_tsum (fun n => ?_) (finite_part_any_heat _ one_pos)
  have hn : (1 : ℝ) ≤ (n : ℕ) := by
    exact_mod_cast Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_factoredNumbers n.2)
  exact Real.rpow_le_rpow_of_exponent_le hn (by linarith)

/-! ## The unit -/

/-- **NAMED ASSUMPTION.** Heat is `c` times the whole's energy. As close as we like to the temperature `kT`, the view is a thermal state
of the whole that holds as much as we like. -/
def AnySize (c kT : ℝ) : Prop :=
  ∃ T : ℕ → ℝ, Tendsto T atTop (𝓝 kT) ∧ (∀ j, 1 < c / T j) ∧ Tendsto (fun j => energy (c / T j)) atTop atTop

/-- **The unit is the temperature.** -/
theorem anySize_iff {c kT : ℝ} (hk : 0 < kT) : AnySize c kT ↔ c = kT := by
  constructor
  · rintro ⟨T, hT, h1, hU⟩
    have h := tendsto_nhds_unique (tendsto_const_nhds.div hT hk.ne') (own_temperature (.of_forall h1) hU)
    rwa [div_eq_one_iff_eq hk.ne'] at h
  · rintro rfl
    have hs : Tendsto (fun j : ℕ => 1 + 1 / ((j : ℝ) + 1)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have hp : ∀ j : ℕ, 1 < 1 + 1 / ((j : ℝ) + 1) := fun j => lt_add_of_pos_right _ (by positivity)
    have e : ∀ j : ℕ, c / (c / (1 + 1 / ((j : ℝ) + 1))) = 1 + 1 / ((j : ℝ) + 1) := fun j => div_div_cancel₀ hk.ne'
    refine ⟨fun j => c / (1 + 1 / ((j : ℝ) + 1)), ?_, fun j => by rw [e]; exact hp j, ?_⟩
    · have := (tendsto_const_nhds (x := c)).div hs one_ne_zero
      rwa [div_one] at this
    · simp only [e]
      exact energy_unbounded.comp (tendsto_nhdsWithin_iff.2 ⟨hs, .of_forall hp⟩)

/-- **THEOREM** (a horizon). Let a view take in any amount as its temperature comes to `kT`. Then the share of it that is within the reach
of any energy goes to zero. -/
theorem anySize_out_of_reach {c kT : ℝ} (h : AnySize c kT) : ∃ T : ℕ → ℝ, Tendsto T atTop (𝓝 kT) ∧
    ∀ E, Tendsto (fun j => within E (c / T j)) atTop (𝓝 0) := by
  obtain ⟨T, hT, h1, hU⟩ := h
  exact ⟨T, hT, fun E => (horizon_out_of_reach E).comp
    (tendsto_nhdsWithin_iff.2 ⟨own_temperature (.of_forall h1) hU, .of_forall h1⟩)⟩

/-! ## Any state of the whole -/

/-- A state of the whole, as weights on its levels, with finite energy. -/
structure Held where
  p : ℕ → ℝ
  nonneg : ∀ n, 0 ≤ p n
  zero : p 0 = 0
  sum_one : HasSum p 1
  finite : Summable fun n : ℕ => p n * Real.log n

namespace Held

/-- Its energy. -/
def energy (σ : Held) : ℝ := ∑' n : ℕ, σ.p n * Real.log n

/-- Its entropy. -/
def entropy (σ : Held) : ℝ := ∑' n : ℕ, -(σ.p n * Real.log (σ.p n))

theorem energy_nonneg (σ : Held) : 0 ≤ σ.energy :=
  tsum_nonneg fun n => mul_nonneg (σ.nonneg n) (Real.log_natCast_nonneg n)

theorem le_one (σ : Held) (n : ℕ) : σ.p n ≤ 1 := le_hasSum σ.sum_one n fun m _ => σ.nonneg m

end Held

variable {β₀ : ℝ}

/-- **No state of the levels `A` holds more than this**, at any `β` at which those levels have a thermal state. -/
theorem entropy_le_on {A : Set ℕ} (h : Summable (A.indicator (weight β))) (σ : Held) (hA : ∀ n, σ.p n ≠ 0 → n ∈ A) :
    σ.entropy ≤ β * σ.energy + Real.log (∑' n, A.indicator (weight β) n) := by
  set Z := ∑' n, A.indicator (weight β) n
  have w0 : ∀ n, 0 ≤ A.indicator (weight β) n := Set.indicator_nonneg fun n _ => weight_nonneg β n
  have wpos : ∀ {n}, 0 < σ.p n → 0 < n ∧ 0 < weight β n ∧ A.indicator (weight β) n = weight β n := fun {n} h0 => by
    have hn : 0 < n := Nat.pos_of_ne_zero fun e => by rw [e, σ.zero] at h0; exact lt_irrefl _ h0
    exact ⟨hn, Real.rpow_pos_of_pos (Nat.cast_pos.2 hn) _, Set.indicator_of_mem (hA n h0.ne') _⟩
  have hZ : 0 < Z := by
    obtain ⟨n, hn⟩ : ∃ n, σ.p n ≠ 0 := by
      by_contra! e
      exact zero_ne_one (hasSum_zero.unique (by simpa only [funext e] using σ.sum_one))
    obtain ⟨-, h1, h2⟩ := wpos ((σ.nonneg n).lt_of_ne' hn)
    exact h1.trans_le (h2.symm.le.trans (h.le_tsum n fun m _ => w0 m))
  set g : ℕ → ℝ := fun n => β * (σ.p n * Real.log n) + Real.log Z * σ.p n + (A.indicator (weight β) n / Z - σ.p n)
  have hg : HasSum g (β * σ.energy + Real.log Z * 1 + (Z / Z - 1)) :=
    ((σ.finite.hasSum.mul_left β).add (σ.sum_one.mul_left _)).add ((h.hasSum.div_const _).sub σ.sum_one)
  have le : ∀ n, -(σ.p n * Real.log (σ.p n)) ≤ g n := fun n => by
    rcases (σ.nonneg n).eq_or_lt with h0 | h0
    · simp only [g, ← h0]
      simpa using div_nonneg (w0 n) hZ.le
    · obtain ⟨hn, hw, e⟩ := wpos h0
      have h1 := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos (div_pos hw hZ) h0)) h0.le
      rw [Real.log_div (div_pos hw hZ).ne' h0.ne', Real.log_div hw.ne' hZ.ne', weight_eq β hn, Real.log_exp, ← weight_eq β hn,
        show σ.p n * (weight β n / Z / σ.p n - 1) = weight β n / Z - σ.p n by field_simp] at h1
      simp only [g, e]
      linarith
  have hs : Summable fun n => -(σ.p n * Real.log (σ.p n)) :=
    .of_nonneg_of_le (fun n => neg_nonneg.2 (mul_nonpos_of_nonneg_of_nonpos (σ.nonneg n)
      (Real.log_nonpos (σ.nonneg n) (σ.le_one n)))) le hg.summable
  have := hasSum_le le hs.hasSum hg
  rwa [div_self hZ.ne', sub_self, add_zero, mul_one] at this

/-- **No state holds more than this**, at any `β > 1`. -/
theorem entropy_le (h : 1 < β) (σ : Held) : σ.entropy ≤ β * σ.energy + Real.log (partition β) := by
  simpa [partition] using entropy_le_on (A := Set.univ) (by simpa using hot_iff.2 h) σ fun _ _ => trivial

/-- The thermal state as a state. -/
def thermal (h : 1 < β) : Held where
  p n := weight β n / partition β
  nonneg n := div_nonneg (weight_nonneg β n) (zero_le_one.trans (one_le_partition h))
  zero := by simp [weight, Real.zero_rpow (show -β ≠ 0 by linarith)]
  sum_one := by
    have := (hot_iff.2 h).hasSum.div_const (partition β)
    rwa [← partition, div_self (one_pos.trans_le (one_le_partition h)).ne'] at this
  finite := ((summable_energy h).div_const (partition β)).congr fun n => by ring

theorem thermal_energy (h : 1 < β) : (thermal h).energy = energy β := by
  rw [Held.energy, energy, ← tsum_div_const]
  exact tsum_congr fun n => by simp only [thermal]; ring

theorem thermal_entropy (h : 1 < β) : (thermal h).entropy = entropy β := by
  rw [Held.entropy, entropy, ← tsum_neg]
  rfl

/-! ## The least waste -/

/-- The heat of a crossing, in units of the temperature: what the whole's energy grows by from the thermal state at `β₀`, times `β₀`. -/
def heat (β₀ : ℝ) (σ : Held) : ℝ := β₀ * (σ.energy - energy β₀)

/-- What is not gained as entropy. -/
def waste (β₀ : ℝ) (σ : Held) : ℝ := heat β₀ σ - (σ.entropy - entropy β₀)

/-- For each `β > 1` at least the share `1 - β/β₀` is wasted, up to a constant. -/
theorem waste_ge (h₀ : 0 < β₀) (h : 1 < β) (σ : Held) :
    (1 - β / β₀) * heat β₀ σ - (β * energy β₀ + Real.log (partition β) - entropy β₀) ≤ waste β₀ σ := by
  have h1 := entropy_le h σ
  have e : β / β₀ * heat β₀ σ = β * (σ.energy - energy β₀) := by
    rw [heat]
    field_simp
  rw [waste, sub_mul, one_mul, e]
  linarith

/-- **THEOREM** (the least waste). For large crossings the share wasted is at least `1 - 1/β₀`, whatever the states after. -/
theorem least_waste (h₀ : 1 < β₀) {ι : Type*} {l : Filter ι} (σ : ι → Held) (hQ : Tendsto (fun i => heat β₀ (σ i)) l atTop)
    {a : ℝ} (ha : a < 1 - 1 / β₀) : ∀ᶠ i in l, a < waste β₀ (σ i) / heat β₀ (σ i) := by
  have hp : 0 < β₀ := one_pos.trans h₀
  -- a `β` between `1` and `(1 - a) β₀`
  have h1 : 1 < (1 - a) * β₀ := by
    have : 1 / β₀ < 1 - a := by linarith
    rwa [div_lt_iff₀ hp] at this
  obtain ⟨β, hβ, hβ'⟩ := exists_between h1
  have hs : 0 < 1 - β / β₀ - a := by
    have : β / β₀ < 1 - a := by rwa [div_lt_iff₀ hp]
    linarith
  set c := β * energy β₀ + Real.log (partition β) - entropy β₀
  filter_upwards [hQ.eventually_gt_atTop 0, hQ.eventually_gt_atTop (c / (1 - β / β₀ - a))] with i h0 hi
  rw [lt_div_iff₀ h0]
  rw [div_lt_iff₀ hs] at hi
  have := waste_ge hp hβ (σ i)
  linarith

/-- **THEOREM** (it is reached). Thermal states nearer to the whole's own temperature take in any amount and waste just that share. -/
theorem least_waste_reached (h₀ : 1 < β₀) :
    Tendsto (fun β => β₀ * (energy β - energy β₀)) (𝓝[>] 1) atTop ∧
    Tendsto (fun β => (β₀ * (energy β - energy β₀) - (entropy β - entropy β₀)) / (β₀ * (energy β - energy β₀))) (𝓝[>] 1)
      (𝓝 (1 - 1 / β₀)) := by
  have hp : 0 < β₀ := one_pos.trans h₀
  have hQ : Tendsto (fun β => β₀ * (energy β - energy β₀)) (𝓝[>] 1) atTop :=
    (tendsto_atTop_add_const_right _ (-energy β₀) energy_unbounded).const_mul_atTop hp
  refine ⟨hQ, ?_⟩
  have inv := tendsto_inv_atTop_zero.comp energy_unbounded
  have num := holds_its_energy.sub (inv.const_mul (entropy β₀))
  have den := (tendsto_const_nhds (x := (1 : ℝ))).sub (inv.const_mul (energy β₀)) |>.const_mul β₀
  have := (tendsto_const_nhds (x := (1 : ℝ))).sub (num.div den (by simpa using hp.ne'))
  simp only [mul_zero, sub_zero, mul_one] at this
  refine this.congr' ?_
  filter_upwards [energy_unbounded.eventually_gt_atTop 0, hQ.eventually_gt_atTop 0] with β hU h
  have hd : energy β - energy β₀ ≠ 0 := fun e => by rw [e, mul_zero] at h; exact lt_irrefl _ h
  have hd' : 1 - energy β₀ * (energy β)⁻¹ ≠ 0 := fun e => hd (by field_simp at e; linarith)
  simp only [Pi.div_apply, Function.comp]
  field_simp

/-- **THEOREM** (near its own temperature the whole wastes as little as we like), in crossings as large as we like. -/
theorem as_little_as_we_like {ε : ℝ} (hε : 0 < ε) (B : ℝ) :
    ∃ β₀, 1 < β₀ ∧ ∃ σ : Held, B ≤ heat β₀ σ ∧ 0 < heat β₀ σ ∧ waste β₀ σ / heat β₀ σ < ε := by
  have h₀ : 1 < 1 + ε := by linarith
  have hs : 1 - 1 / (1 + ε) < ε := by
    rw [sub_lt_iff_lt_add, ← sub_lt_iff_lt_add', lt_div_iff₀ (by linarith)]
    nlinarith
  obtain ⟨hQ, hW⟩ := least_waste_reached h₀
  obtain ⟨β, h1, h2, h3, h4⟩ := ((hQ.eventually_ge_atTop B).and ((hQ.eventually_gt_atTop 0).and
    ((hW.eventually (gt_mem_nhds hs)).and self_mem_nhdsWithin))).exists
  refine ⟨1 + ε, h₀, thermal h4, ?_, ?_, ?_⟩ <;>
    simp only [waste, heat, thermal_energy, thermal_entropy] <;> assumption

/-! ## Gravity needs the whole's own temperature -/

open DimensionalUnification.S6 DimensionalUnification.Chain DimensionalUnification.WholeCells

variable {M : Type*} {d : ℕ} {F : SpacetimeHorizonField M d}

/-- **NAMED ASSUMPTION.** The horizon at `x` is a view of the whole at the inverse temperature `β₀ x`. What crosses leaves the whole in some
state. The heat is what its energy grew by, and no more is registered than its entropy grew by. -/
def ViewsAt (R : NearlyRegisters F) (β₀ : M → ℝ) : Prop :=
  ∀ x k (hk : IsNull k), ∃ σ : Held, (F.horizon x).deltaQ k = (F.horizon x).TU * heat (β₀ x) σ ∧
    (R.crossing x k hk).registered ≤ σ.entropy - entropy (β₀ x)

/-- **THEOREM** (gravity needs the whole's own temperature). Where a horizon is a view of the whole at a fixed `β₀ > 1`,
Einstein's equation leaves no heat to cross it. -/
theorem no_matter_away (hd : 3 ≤ d) (R : NearlyRegisters F) {β : M → ℝ} (V : ViewsAt R β)
    (E : ∃ Λ : ℝ, ∀ x : M,
      F.R x - ((1 / 2 : ℝ) * minkowskiTrace (F.R x)) • minkowskiMatrix d + Λ • minkowskiMatrix d =
        (8 * Real.pi * newtonG F.ħ F.η) • F.T x) {x : M} (h₀ : 1 < β x) (k : Fin d → ℝ)
    (hk : IsNull k) : (F.horizon x).deltaQ k = 0 := by
  obtain ⟨β₀, hβ⟩ : ∃ b, b = β x := ⟨_, rfl⟩
  rw [← hβ] at h₀
  have hp : 0 < β₀ := one_pos.trans h₀
  have hT : 0 < (F.horizon x).TU := (horizonBath (F.horizon x)).hkT
  have hW := (R.einstein_iff_waste_vanishes hd).2 E x k hk
  choose σ hσ hr using fun n => V x _ (isNull_smul hk (size_ne n))
  simp only [← hβ] at hσ hr
  have q : ∀ n, heat β₀ (σ n) = size n ^ 2 * ((F.horizon x).deltaQ k / (F.horizon x).TU) := fun n => by
    have := hσ n
    rw [deltaQ_smul x hk (size_ne n)] at this
    field_simp
    linarith
  rcases lt_trichotomy ((F.horizon x).deltaQ k) 0 with hn | h0 | hpos
  · -- the energy of the whole is never negative
    have h1 : Tendsto (fun n => heat β₀ (σ n)) atTop atBot := by
      simp only [q]
      exact size_sq_tendsto.atTop_mul_const_of_neg (div_neg_of_neg_of_pos hn hT)
    obtain ⟨n, hn⟩ := (h1.eventually_lt_atBot (-(β₀ * energy β₀))).exists
    have := mul_nonneg hp.le (σ n).energy_nonneg
    rw [heat] at hn
    linarith
  · exact h0
  · exfalso
    have h1 : Tendsto (fun n => heat β₀ (σ n)) atTop atTop := by
      simp only [q]
      exact size_sq_tendsto.atTop_mul_const (div_pos hpos hT)
    have ha : (1 - 1 / β₀) / 2 < 1 - 1 / β₀ := by
      have : 1 / β₀ < 1 := (div_lt_one hp).2 h₀
      linarith
    have ha0 : 0 < (1 - 1 / β₀) / 2 := by
      have : 1 / β₀ < 1 := (div_lt_one hp).2 h₀
      linarith
    have hev := least_waste h₀ σ h1 ha
    have hlim := hW.eventually (gt_mem_nhds (mul_pos ha0 hpos))
    obtain ⟨n, h2, h3, h4⟩ := (hev.and (hlim.and (h1.eventually_gt_atTop 0))).exists
    have hs : 0 < size n ^ 2 := by have := size_ne n; positivity
    rw [lt_div_iff₀ h4, q n] at h2
    rw [div_lt_iff₀ hs, Crossing.waste, ← R.heat_eq, hσ n] at h3
    change (F.horizon x).TU * heat β₀ (σ n) - (F.horizon x).TU * _ < _ at h3
    have h5 := mul_le_mul_of_nonneg_left (hr n) hT.le
    have h6 := mul_lt_mul_of_pos_left h2 hT
    have h7 : (F.horizon x).TU * ((1 - 1 / β₀) / 2 * (size n ^ 2 * ((F.horizon x).deltaQ k / (F.horizon x).TU))) =
        (1 - 1 / β₀) / 2 * (F.horizon x).deltaQ k * size n ^ 2 := by field_simp
    rw [h7, waste, mul_sub] at h6
    linarith

end

end DimensionalUnification.Temperature

namespace DimensionalUnification.Geometry.Spacetime

open Filter Topology DimensionalUnification.S6 DimensionalUnification.Chain DimensionalUnification.Levels

variable {d : ℕ} (S : Spacetime d) (K : Scales d)

/-- **Area is the most that the prime whole can hold at the energy that crosses, exactly when Einstein's equation holds.** That energy is
never negative. At each point heat is `c p` times the whole's energy, with `c p` not given, and the horizons there take in any amount at
their temperature. The limit is over many independent crossings alike. -/
theorem einstein_iff_most (hd : 3 ≤ d) (pos : ∀ p k, IsNull k → 0 ≤ S.heatAcross K p k) (c : Vec d → ℝ)
    (any : ∀ p, Temperature.AnySize (c p) (S.bath K p).kT) :
    (∀ p k, IsNull k → Tendsto (fun N : ℕ => most (N * (S.heatAcross K p k / c p)) / N) atTop (𝓝 (S.areaEntropy K p k))) ↔
      ∃ Λ : ℝ, ∀ a b, einsteinTensor S.metric a b + C Λ * S.metric.g a b =
        C (8 * Real.pi * newtonG K.ħ K.η) * S.T a b := by
  rw [← S.einstein_iff_absorbed K hd]
  refine forall_congr' fun p => forall_congr' fun k => imp_congr_right fun hk => ?_
  have hT := (S.bath K p).hkT
  rw [(Temperature.anySize_iff hT).1 (any p), FirstLaw.absorbed_iff, mul_comm, ← div_eq_iff hT.ne']
  have h := tendsto_most (div_nonneg (pos p k hk) hT.le)
  exact ⟨tendsto_nhds_unique h, fun e => e ▸ h⟩

end DimensionalUnification.Geometry.Spacetime

#print axioms DimensionalUnification.Temperature.hot_iff
#print axioms DimensionalUnification.Temperature.own_temperature
#print axioms DimensionalUnification.Temperature.holds_its_energy
#print axioms DimensionalUnification.Temperature.finite_part_any_heat
#print axioms DimensionalUnification.Temperature.horizon_out_of_reach
#print axioms DimensionalUnification.Temperature.anySize_iff
#print axioms DimensionalUnification.Temperature.anySize_out_of_reach
#print axioms DimensionalUnification.Temperature.entropy_le
#print axioms DimensionalUnification.Temperature.least_waste
#print axioms DimensionalUnification.Temperature.least_waste_reached
#print axioms DimensionalUnification.Temperature.as_little_as_we_like
#print axioms DimensionalUnification.Temperature.no_matter_away
#print axioms DimensionalUnification.Geometry.Spacetime.einstein_iff_most
