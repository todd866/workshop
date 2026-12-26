import DimensionalUnification.Hangs.Temperature

/-!
# Which modes a horizon couples to

The whole has a mode for every prime, and the level `n` has the primes of `n` excited, with energy `log n` (`Levels`). What crosses a horizon is a
state of the whole. The horizon couples to some of the modes, `S`, and exchanges with the state as those modes show it (`seen`): its marginal on
`S`. Heat is the energy that crosses, in units of the temperature (`Temperature.anySize_iff`). Heat that is not matched by entropy in those modes is
dissipated. Einstein's equation holds exactly when nothing is dissipated (the core), so the question is what `S` has to be.
* `uncoupled_produces_entropy`: **energy in a mode that the horizon does not couple to is dissipated, all of it.** One inequality holds for every
  state that crosses. `uncoupled_share`: so in large crossings the fraction dissipated is at least the fraction of the energy in the modes that are
  not coupled.
* `canAbsorb_iff`: let what crosses be carried by the modes `K`. A horizon that couples to `S` can absorb it in any amount, with as little
  dissipation as we like, **exactly when** the modes in both are not thin. A set of primes is `Thin` when `∑ p^(-β)` over it converges for some `β <
  1`.
* `finite_never`: no finite set of modes will do, whatever carries the matter.
* `couples_to_all`: **so a horizon that can absorb every kind of matter couples to every mode, but for a thin set, and that is enough.**

This is the principle of equivalence, asked of the whole. Everything falls in the same way because nothing that carries energy is uncoupled. A
coupling to a few modes is possible for any few (`Whole`), and its entropy falls below the heat as the energy grows. That of a horizon does not, so
what it couples to is the whole.

For that, what crosses need only be one mode excited once, in a superposition over enough modes (`one_quantum`).

**What is taken.** That what crosses is a state of the prime modes with energy `log n`. That heat is that energy, in one unit for all horizons. That
the entropy is that of the level populations: it is the most that these modes can have, since coherence between levels only lowers it.

**What is not shown.** This is about large crossings, and fractions. `CanAbsorb` asks for one state of each size with little enough dissipation, not
that every state has it. A small one can dissipate an amount that does not grow, and a thin set of modes can be uncoupled without being noticed in
every kind of matter, though not in matter that those modes carry. What makes the horizon couple to a mode is not here.

## When a mode is exchanged

The core asks about a whole crossing at once. Here the same is asked at every cut of one light ray of the horizon. The ray has its own affine
parameter `v`. Energy crosses it with density `f v`, never negative, and none crosses after `b` (`Falls`). The heat that a cut at `v` has still to
come is `∫ (u - v) f u` over what lies beyond it (`heat`), and the entropy still to come there is `R v`.
* `done_when_crossed`: **no entropy is gained after its energy has crossed.** This is the second law at each cut and no more.
* `reversible_iff`: **no cut dissipates heat exactly when the entropy comes, at each cut, at a rate in proportion to the energy that has still to
  cross**, and stops when there is none. So the schedule is fixed.
* `grows_ahead`: in the horizon's own time `τ`, with `v = exp (κ τ)`, the entropy gained grows as `exp (κ τ)`, for any matter, until the matter
  begins to cross. It grows by `e` in each `1/κ`, which is `ħ / (2π k T)` at the horizon's temperature.
* `focusing_iff`: let the area at every cut be in proportion to that entropy. Then no cut dissipates heat exactly when light on the ray is focused
  as Einstein's equation says, `A'' = -8πG f`, and the area is steady once nothing more crosses. `steady_after`: it is, if it never shrinks and
  stays finite.
* `share_same`: the fraction still to come at a cut does not depend on how much energy crosses. A mode enters the schedule only through its energy.

One state of the whole can have any amount of entropy (`every_amount`, in the core), so it has room for this schedule at every cut of every ray. The
parameter `v` belongs to the ray, not to the whole: "ahead" is about the order of cuts, and nothing on the ray knows what is coming.

**What is known already.** That the area of an event horizon grows before matter arrives, by a factor `e` in each `1/κ`, is general relativity. What
is added is that with area as the entropy exchanged, this is *when* the exchange happens, and that having no dissipation forces it.

**What is taken.** The second law and the area axiom at every cut of a ray, where the core has them for a crossing. One ray, to first order: its
area answers to the energy that crosses it and to no other ray's, so a mode is exchanged on the rays that it crosses.
-/

namespace DimensionalUnification.HorizonCoupling

open Filter Topology DimensionalUnification.Levels DimensionalUnification.Temperature
open scoped Classical

noncomputable section

variable {S K : Set ℕ} {β : ℝ}

/-! ## The part of a level that some modes show -/

/-- The part of the level `n` that is made of the primes in `S`. -/
def part (S : Set ℕ) (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors with p ∈ S, p ^ n.factorization p

/-- The levels in which only modes in `S` are excited. -/
def made (S : Set ℕ) : Set ℕ := {n | ∀ p, p.Prime → p ∣ n → p ∈ S}

theorem part_pos (S : Set ℕ) (n : ℕ) : 0 < part S n :=
  Finset.prod_pos fun _ hp => pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.1 hp).1).pos _

theorem part_mul (S : Set ℕ) {n : ℕ} (hn : n ≠ 0) : part S n * part Sᶜ n = n := by
  simp only [part, Set.mem_compl_iff]
  exact (Finset.prod_filter_mul_prod_filter_not _ _ _).trans (Nat.prod_factorization_pow_eq_self hn)

theorem part_dvd (S : Set ℕ) {n : ℕ} (hn : n ≠ 0) : part S n ∣ n := ⟨_, (part_mul S hn).symm⟩

theorem part_made (S : Set ℕ) (n : ℕ) : part S n ∈ made S := fun p hp h => by
  obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff hp.prime _).1 h
  obtain ⟨hq, hS⟩ := Finset.mem_filter.1 hq
  rwa [(Nat.prime_dvd_prime_iff_eq hp (Nat.prime_of_mem_primeFactors hq)).1 (hp.dvd_of_dvd_pow hpq)]

theorem part_of_made {n : ℕ} (hn : n ≠ 0) (h : n ∈ made S) : part S n = n := by
  rw [part, Finset.filter_true_of_mem fun p hp => h p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)]
  exact Nat.prod_factorization_pow_eq_self hn

/-! ## The marginal on the coupled modes -/

theorem hasSum_fibres {f : ℕ → ℝ} {a : ℝ} (h : HasSum f a) (r : ℕ → ℕ) : HasSum (fun m => ∑' n : {n // r n = m}, f n) a := by
  have := (Equiv.sigmaFiberEquiv r).hasSum_iff.2 h
  exact this.sigma fun m => (this.summable.sigma_factor m).hasSum

theorem summable_part (S : Set ℕ) (σ : Held) : Summable fun n => σ.p n * Real.log (part S n) :=
  .of_nonneg_of_le (fun n => mul_nonneg (σ.nonneg n) (Real.log_natCast_nonneg _)) (fun n => by
    rcases eq_or_ne n 0 with rfl | hn
    · simp [σ.zero]
    · exact mul_le_mul_of_nonneg_left (Real.log_le_log (Nat.cast_pos.2 (part_pos S n))
        (Nat.cast_le.2 (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (part_dvd S hn)))) (σ.nonneg n)) σ.finite

theorem hasSum_seen (S : Set ℕ) (σ : Held) :
    HasSum (fun m : ℕ => (∑' n : {n // part S n = m}, σ.p n) * Real.log m) (∑' n, σ.p n * Real.log (part S n)) := by
  have := hasSum_fibres (summable_part S σ).hasSum (part S)
  refine this.congr_fun fun m => ?_
  rw [← tsum_mul_right]
  exact tsum_congr fun n => by rw [n.2]

/-- **The state as the modes `S` show it**: its marginal on `S`. -/
def seen (S : Set ℕ) (σ : Held) : Held where
  p m := ∑' n : {n // part S n = m}, σ.p n
  nonneg m := tsum_nonneg fun n => σ.nonneg n
  zero := by
    have : IsEmpty {n // part S n = 0} := ⟨fun n => (part_pos S n).ne' n.2⟩
    exact tsum_empty
  sum_one := hasSum_fibres σ.sum_one _
  finite := (hasSum_seen S σ).summable

theorem seen_made (S : Set ℕ) (σ : Held) (m : ℕ) (h : (seen S σ).p m ≠ 0) : ∃ n, part S n = m ∧ σ.p n ≠ 0 := by
  by_contra! e
  exact h ((tsum_congr fun n : {n // part S n = m} => e n n.2).trans tsum_zero)

/-- The energy in the coupled modes and the energy in the others add up to the energy. -/
theorem seen_add_missed (S : Set ℕ) (σ : Held) : (seen S σ).energy + (seen Sᶜ σ).energy = σ.energy := by
  rw [show (seen S σ).energy = _ from (hasSum_seen S σ).tsum_eq, show (seen Sᶜ σ).energy = _ from (hasSum_seen Sᶜ σ).tsum_eq, Held.energy,
    ← (summable_part S σ).tsum_add (summable_part Sᶜ σ)]
  refine tsum_congr fun n => ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp [σ.zero]
  · rw [← mul_add, ← Real.log_mul (Nat.cast_pos.2 (part_pos _ _)).ne' (Nat.cast_pos.2 (part_pos _ _)).ne', ← Nat.cast_mul, part_mul S hn]

theorem seen_le (S : Set ℕ) (σ : Held) : (seen S σ).energy ≤ σ.energy := by linarith [seen_add_missed S σ, (seen Sᶜ σ).energy_nonneg]

/-- If only modes in `S` are excited, the modes `S` show it all. -/
theorem seen_eq {σ : Held} (h : ∀ n, σ.p n ≠ 0 → n ∈ made S) : (seen S σ).p = σ.p := funext fun m => by
  have fix : ∀ n, σ.p n ≠ 0 → part S n = n := fun n hn => part_of_made (fun e => hn (e ▸ σ.zero)) (h n hn)
  change ∑' n : {n // part S n = m}, σ.p n = σ.p m
  by_cases hm : part S m = m
  · exact tsum_eq_single (⟨m, hm⟩ : {n // part S n = m}) fun n hn => by_contra fun h0 => hn (Subtype.ext ((fix _ h0).symm.trans n.2))
  · rw [not_not.1 (mt (fix m) hm)]
    exact (tsum_congr fun n : {n // part S n = m} => by_contra fun h0 => hm (by
      have : (n : ℕ) = m := (fix _ h0).symm.trans n.2
      exact this ▸ fix _ h0)).trans tsum_zero

/-! ## What is not coupled is dissipated -/

/-- **THEOREM** (what is not coupled is dissipated). Of the energy that crosses, what lies in modes that the horizon does not couple to is
dissipated, and at least the fraction `1 - β` of the rest, but for a constant. Here `β` is any number at which the coupled modes have a thermal
state. -/
theorem uncoupled_produces_entropy (h : Summable ((made S).indicator (weight β))) (σ : Held) :
    (seen Sᶜ σ).energy + (1 - β) * (seen S σ).energy - Real.log (∑' n, (made S).indicator (weight β) n) ≤
      σ.energy - (seen S σ).entropy := by
  have := entropy_le_on h (seen S σ) fun m hm => by obtain ⟨n, rfl, -⟩ := seen_made S σ m hm; exact part_made S n
  linarith [seen_add_missed S σ]

/-- **THEOREM.** In large crossings the fraction dissipated is at least the fraction of the energy that is in the modes not coupled. -/
theorem uncoupled_share {ι : Type*} {l : Filter ι} {σ : ι → Held} (hE : Tendsto (fun i => (σ i).energy) l atTop) {a b : ℝ}
    (ha : ∀ᶠ i in l, a * (σ i).energy ≤ (seen Sᶜ (σ i)).energy) (hb : b < a) :
    ∀ᶠ i in l, b < ((σ i).energy - (seen S (σ i)).entropy) / (σ i).energy := by
  set β := 1 + (a - b) / 2
  have hs : Summable ((made S).indicator (weight β)) := (hot_iff.2 (show 1 < β by simp only [β]; linarith)).indicator _
  set c := Real.log (∑' n, (made S).indicator (weight β) n)
  filter_upwards [ha, hE.eventually_gt_atTop 0, hE.eventually_gt_atTop (c / ((a - b) / 2))] with i h1 h2 h3
  rw [div_lt_iff₀ (by linarith)] at h3
  rw [lt_div_iff₀ h2]
  have h4 := uncoupled_produces_entropy hs (σ i)
  have h5 := mul_le_mul_of_nonneg_left (seen_le S (σ i)) (show 0 ≤ (a - b) / 2 by linarith)
  simp only [β] at h4
  linarith

/-! ## Which modes will do -/

/-- A set of primes is **thin** when `∑ p^(-β)` over it converges for some `β < 1`. -/
def Thin (S : Set ℕ) : Prop := ∃ β < 1, Summable fun p : Nat.Primes => S.indicator (weight β) p

theorem weight_anti {β γ : ℝ} (h : β ≤ γ) {n : ℕ} (hn : 0 < n) : weight γ n ≤ weight β n :=
  Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (neg_le_neg h)

theorem summable_at {β γ : ℝ} (h : β ≤ γ) (hs : Summable fun p : Nat.Primes => S.indicator (weight β) p) :
    Summable fun p : Nat.Primes => S.indicator (weight γ) p :=
  .of_nonneg_of_le (fun _ => Set.indicator_nonneg (fun n _ => weight_nonneg γ n) _)
    (fun p => Set.indicator_le_indicator (weight_anti h p.2.pos)) hs

theorem weight_mul (β : ℝ) (m n : ℕ) : weight β (m * n) = weight β m * weight β n := by
  rw [weight, Nat.cast_mul, Real.mul_rpow m.cast_nonneg n.cast_nonneg, weight, weight]

/-- The weights of the levels made of `S`. They multiply. -/
def weights (S : Set ℕ) (β : ℝ) : ℕ →* ℝ where
  toFun := (made S).indicator (weight β)
  map_one' := by rw [Set.indicator_of_mem fun p hp h => absurd (Nat.dvd_one.1 h) hp.ne_one, weight_one]
  map_mul' m n := by
    have : m * n ∈ made S ↔ m ∈ made S ∧ n ∈ made S :=
      ⟨fun h => ⟨fun p hp hd => h p hp (hd.mul_right n), fun p hp hd => h p hp (hd.mul_left m)⟩,
        fun h p hp hd => (hp.dvd_mul.1 hd).elim (h.1 p hp) (h.2 p hp)⟩
    by_cases h1 : m ∈ made S <;> by_cases h2 : n ∈ made S <;> simp [Set.indicator, this, h1, h2, weight_mul]

theorem weights_apply (S : Set ℕ) (β : ℝ) (n : ℕ) : weights S β n = (made S).indicator (weight β) n := rfl

theorem weights_nonneg (S : Set ℕ) (β : ℝ) (n : ℕ) : 0 ≤ weights S β n := by
  rw [weights_apply]
  exact Set.indicator_nonneg (fun n _ => weight_nonneg β n) n

theorem weights_prime (S : Set ℕ) (β : ℝ) (p : Nat.Primes) : weights S β p = S.indicator (weight β) p := by
  have : (p : ℕ) ∈ made S ↔ (p : ℕ) ∈ S :=
    ⟨fun h => h p p.2 dvd_rfl, fun h q hq hd => (Nat.prime_dvd_prime_iff_eq hq p.2).1 hd ▸ h⟩
  rw [weights_apply]
  by_cases h : (p : ℕ) ∈ S <;> simp [Set.indicator, this, h]

theorem weight_two (h0 : 0 < β) : weight β 2 < 1 := by
  rw [weight]
  exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)

theorem weights_le (h0 : 0 < β) {p : ℕ} (hp : p.Prime) : weights S β p ≤ weight β 2 := by
  have : weight β p ≤ weight β 2 := by
    rw [weight, weight]
    exact Real.rpow_le_rpow_of_nonpos (by norm_num) (by exact_mod_cast hp.two_le) (by linarith)
  rw [weights_apply, Set.indicator_apply]
  split_ifs
  exacts [this, weight_nonneg β 2]

/-- One prime's factor is at most an exponential of its weight. -/
theorem factor_le (h0 : 0 < β) {p : ℕ} (hp : p.Prime) :
    (1 - weights S β p)⁻¹ ≤ Real.exp ((1 - weight β 2)⁻¹ * weights S β p) := by
  have h1 := weights_le (S := S) h0 hp
  have h2 := weight_two h0
  have h3 : (1 - weights S β p)⁻¹ = (1 - weights S β p)⁻¹ * weights S β p + 1 := by
    have : 1 - weights S β p ≠ 0 := by linarith
    field_simp
    ring
  rw [h3]
  exact (Real.add_one_le_exp _).trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (inv_anti₀ (by linarith) (by linarith))
    (weights_nonneg S β p)))

theorem product_le (h0 : 0 < β) (hs : Summable fun p : Nat.Primes => S.indicator (weight β) p) (P : Finset ℕ) :
    ∏ p ∈ P with p.Prime, (1 - weights S β p)⁻¹ ≤ Real.exp ((1 - weight β 2)⁻¹ * ∑' p : Nat.Primes, S.indicator (weight β) p) := by
  have h2 := weight_two h0
  refine (Finset.prod_le_prod₀ (fun p hp => inv_nonneg.2 (by linarith [weights_le (S := S) h0 (Finset.mem_filter.1 hp).2]))
    fun p hp => factor_le h0 (Finset.mem_filter.1 hp).2).trans ?_
  rw [← Real.exp_sum, ← Finset.mul_sum]
  refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (by linarith)))
  rw [← Finset.sum_subtype_eq_sum_filter]
  have key : ∀ Q : Finset Nat.Primes, ∑ p ∈ Q, weights S β p ≤ ∑' p : Nat.Primes, S.indicator (weight β) p := fun Q => by
    rw [Finset.sum_congr rfl fun p _ => weights_prime S β p]
    exact hs.sum_le_tsum Q fun p _ => Set.indicator_nonneg (fun n _ => weight_nonneg β n) _
  exact key _

/-- If the sum over the primes in `S` converges, so does the sum over the levels made of them. -/
theorem made_summable (h0 : 0 < β) (hs : Summable fun p : Nat.Primes => S.indicator (weight β) p) :
    Summable ((made S).indicator (weight β)) := by
  refine summable_of_sum_le (c := Real.exp ((1 - weight β 2)⁻¹ * ∑' p : Nat.Primes, S.indicator (weight β) p))
    (fun n => Set.indicator_nonneg (fun n _ => weight_nonneg β n) n) fun T => ?_
  -- a finite sum is at most the product over the primes up to its end
  set P := Finset.range (T.sup id + 1) with hP
  obtain ⟨h1, h2⟩ := EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_geometric (f := weights S β)
    (fun hp => by rw [Real.norm_of_nonneg (weights_nonneg S β _)]; exact (weights_le h0 hp).trans_lt (weight_two h0)) P
  refine le_trans ?_ (product_le h0 hs P)
  rw [← h2.tsum_eq, tsum_subtype (Nat.factoredNumbers P) (weights S β)]
  refine le_trans (Finset.sum_le_sum fun n hn => ?_) ((summable_subtype_iff_indicator.1 h1.of_norm).sum_le_tsum T fun n _ =>
    Set.indicator_nonneg (fun n _ => weights_nonneg S β n) n)
  rcases eq_or_ne n 0 with rfl | h
  · have : (made S).indicator (weight β) 0 ≤ 0 := Set.indicator_apply_le' (fun _ => by
      simp [weight, Real.zero_rpow (show -β ≠ 0 by linarith)]) fun _ => le_rfl
    exact this.trans (Set.indicator_nonneg (fun n _ => weights_nonneg S β n) 0)
  · rw [Set.indicator_of_mem (s := Nat.factoredNumbers P)]
    · rfl
    · exact Nat.mem_factoredNumbers_of_primeFactors_subset h fun p hp => by
        have := Nat.le_of_mem_primeFactors hp
        have : n ≤ T.sup id := Finset.le_sup (f := id) hn
        simp only [hP, Finset.mem_range]; omega

/-- A horizon that couples to `S` **can absorb** what the modes `K` carry: in any amount, with as little dissipation as we like. -/
def CanAbsorb (S K : Set ℕ) : Prop := ∀ ε > 0, ∀ B : ℝ, ∃ σ : Held, (∀ n, σ.p n ≠ 0 → n ∈ made K) ∧ B ≤ σ.energy ∧
  (1 - ε) * σ.energy ≤ (seen S σ).entropy

/-- **One quantum is enough.** If `S` is not thin, one mode excited once, in a superposition over enough modes of `S`, has as much of its energy
matched by entropy as we like. -/
theorem one_quantum (hS : ¬ Thin S) (h0 : 0 < β) (h1 : β < 1) {M : ℝ} (hM : 0 ≤ M) :
    ∃ σ : Held, (∀ n, σ.p n ≠ 0 → n.Prime ∧ n ∈ S) ∧ M ≤ σ.energy ∧ β * σ.energy ≤ σ.entropy := by
  obtain ⟨F, hF⟩ : ∃ F : Finset Nat.Primes, 2 * Real.exp (2 * M) < ∑ p ∈ F, S.indicator (weight β) p := by
    by_contra! e
    exact hS ⟨β, h1, summable_of_sum_le (fun p => Set.indicator_nonneg (fun n _ => weight_nonneg β n) _) e⟩
  let emb : Nat.Primes ↪ ℕ := ⟨fun p => p, Nat.Primes.coe_nat_injective⟩
  let A : Finset ℕ := (F.map emb).filter (· ∈ S)
  have hA : ∀ n ∈ A, n.Prime ∧ n ∈ S := fun n hn => by
    obtain ⟨h, hs⟩ := Finset.mem_filter.1 hn
    obtain ⟨p, -, rfl⟩ := Finset.mem_map.1 h
    exact ⟨p.2, hs⟩
  set Z := ∑ n ∈ A, weight β n with hZ
  have eZ : ∑ p ∈ F, S.indicator (weight β) p = Z := by
    rw [hZ, Finset.sum_filter]
    exact (Finset.sum_map F emb fun n => if n ∈ S then weight β n else 0).symm
  rw [eZ] at hF
  have he := Real.exp_pos (2 * M)
  have Z0 : 0 < Z := by linarith
  have Z1 : 1 ≤ Z := by linarith [Real.one_le_exp (show 0 ≤ 2 * M by linarith)]
  have fin : ∀ g : ℕ → ℝ, HasSum (fun n => if n ∈ A then g n else 0) (∑ n ∈ A, g n) := fun g => by
    have : HasSum (fun n => if n ∈ A then g n else 0) (∑ n ∈ A, if n ∈ A then g n else 0) :=
      hasSum_sum_of_ne_finset_zero fun n hn => ite_eq_right hn
    convert this using 1
    exact Finset.sum_congr rfl fun n hn => (ite_eq_left hn).symm
  let σ : Held :=
    { p := fun n => if n ∈ A then weight β n / Z else 0
      nonneg := fun n => by split_ifs; exacts [div_nonneg (weight_nonneg _ _) Z0.le, le_rfl]
      zero := ite_eq_right fun h => Nat.not_prime_zero (hA 0 h).1
      sum_one := by have := fin fun n => weight β n / Z; rwa [← Finset.sum_div, ← hZ, div_self Z0.ne'] at this
      finite := ((fin fun n => weight β n / Z * Real.log n).summable).congr fun n => by split_ifs <;> simp }
  have hE : σ.energy = (∑ n ∈ A, weight β n * Real.log n) / Z := by
    rw [Finset.sum_div, ← (fin fun n => weight β n * Real.log n / Z).tsum_eq]
    exact tsum_congr fun n => by simp only [σ]; split_ifs <;> ring
  have hH : σ.entropy = β * σ.energy + Real.log Z := by
    have e : ∀ n ∈ A, -(weight β n / Z * Real.log (weight β n / Z)) = β * (weight β n * Real.log n / Z) + Real.log Z * (weight β n / Z) :=
      fun n hn => by
        have hn := (hA n hn).1.pos
        have hw : 0 < weight β n := Real.rpow_pos_of_pos (Nat.cast_pos.2 hn) _
        rw [Real.log_div hw.ne' Z0.ne']
        conv_lhs => rw [weight_eq β hn, Real.log_exp, ← weight_eq β hn]
        ring
    have : σ.entropy = ∑ n ∈ A, -(weight β n / Z * Real.log (weight β n / Z)) := by
      rw [← (fin fun n => -(weight β n / Z * Real.log (weight β n / Z))).tsum_eq]
      exact tsum_congr fun n => by simp only [σ]; split_ifs <;> simp
    rw [this, Finset.sum_congr rfl e, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_div, ← Finset.sum_div, ← hZ,
      div_self Z0.ne', mul_one, hE]
  refine ⟨σ, fun n hn => hA n (by_contra fun h => hn (ite_eq_right h)), ?_, by rw [hH]; linarith [Real.log_nonneg Z1]⟩
  -- few levels have energy below `2 M`, and they weigh at most one each
  have low : 2 * M * Z - 2 * M * Real.exp (2 * M) ≤ ∑ n ∈ A, weight β n * Real.log n := by
    have h2 : ∀ n ∈ A, 2 * M * weight β n - 2 * M * (if n ∈ states (2 * M) then 1 else 0) ≤ weight β n * Real.log n := fun n hn => by
      have hn := (hA n hn).1.pos
      have w0 := weight_nonneg β n
      have w1 : weight β n ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn) (by linarith)
      split_ifs with h
      · nlinarith [mul_nonneg w0 (Real.log_natCast_nonneg n)]
      · have : 2 * M ≤ Real.log n := (not_le.1 fun h' => h (mem_states.2 ⟨hn, h'⟩)).le
        nlinarith
    have h3 : ∑ n ∈ A, (if n ∈ states (2 * M) then (1 : ℝ) else 0) ≤ Real.exp (2 * M) := by
      rw [Finset.sum_boole]
      refine le_trans (Nat.cast_le.2 (Finset.card_le_card (t := states (2 * M)) fun n hn => (Finset.mem_filter.1 hn).2)) ?_
      rw [card_states]
      exact Nat.floor_le he.le
    have h4 := Finset.sum_le_sum h2
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← hZ] at h4
    nlinarith
  rw [hE, le_div_iff₀ Z0]
  nlinarith

/-- **THEOREM** (which modes will do). A horizon that couples to `S` can absorb what the modes `K` carry exactly when the modes in both are not
thin. -/
theorem canAbsorb_iff : CanAbsorb S K ↔ ¬ Thin (S ∩ K) := by
  constructor
  · rintro h ⟨γ, hγ, hs⟩
    obtain ⟨β, hβ, h1⟩ := exists_between (max_lt hγ one_pos)
    have hm := made_summable ((le_max_right _ _).trans_lt hβ) (summable_at ((le_max_left _ _).trans hβ.le) hs)
    set c := Real.log (∑' n, (made (S ∩ K)).indicator (weight β) n)
    obtain ⟨σ, hK, hB, hH⟩ := h ((1 - β) / 2) (by linarith) (c / ((1 - β) / 2) + 1)
    have := entropy_le_on hm (seen S σ) fun m hm => by
      obtain ⟨n, rfl, hn⟩ := seen_made S σ m hm
      exact fun p hp hd => ⟨part_made S n p hp hd, hK n hn p hp (hd.trans (part_dvd S fun e => hn (e ▸ σ.zero)))⟩
    have h2 := mul_le_mul_of_nonneg_left (seen_le S σ) ((le_max_right γ 0).trans hβ.le)
    have h3 : c < (1 - β) / 2 * σ.energy := by rw [← div_lt_iff₀' (by linarith)]; linarith
    nlinarith
  · intro h ε hε B
    obtain ⟨σ, hσ, hE, hH⟩ := one_quantum h (β := max (1 - ε) (1 / 2)) (by positivity) (max_lt (by linarith) (by norm_num)) (le_max_right B 0)
    have mem : ∀ n, σ.p n ≠ 0 → n ∈ made (S ∩ K) := fun n hn p hp hd => (Nat.prime_dvd_prime_iff_eq hp (hσ n hn).1).1 hd ▸ (hσ n hn).2
    refine ⟨σ, fun n hn p hp hd => (mem n hn p hp hd).2, (le_max_left _ _).trans hE, ?_⟩
    have e : (seen S σ).entropy = σ.entropy := by
      rw [Held.entropy, seen_eq fun n hn p hp hd => (mem n hn p hp hd).1, Held.entropy]
    rw [e]
    exact (mul_le_mul_of_nonneg_right (le_max_left _ _) σ.energy_nonneg).trans hH

/-- The primes are not thin. -/
theorem all_not_thin : ¬ Thin Set.univ := by
  rintro ⟨β, hβ, h⟩
  have := Nat.Primes.summable_rpow.1 (h.congr fun p => by rw [Set.indicator_univ, weight])
  linarith

theorem Thin.union (h : Thin S) (h' : Thin K) : Thin (S ∪ K) := by
  obtain ⟨β, h1, h2⟩ := h
  obtain ⟨γ, h3, h4⟩ := h'
  refine ⟨max β γ, max_lt h1 h3, .of_nonneg_of_le (fun _ => Set.indicator_nonneg (fun n _ => weight_nonneg _ n) _) (fun p => ?_)
    ((summable_at (le_max_left β γ) h2).add (summable_at (le_max_right β γ) h4))⟩
  have w := weight_nonneg (max β γ) p
  by_cases a : (p : ℕ) ∈ S <;> by_cases b : (p : ℕ) ∈ K <;> simp [Set.indicator, a, b, w]

theorem Thin.mono (h : Thin K) (hS : S ⊆ K) : Thin S := by
  obtain ⟨β, h1, h2⟩ := h
  exact ⟨β, h1, .of_nonneg_of_le (fun _ => Set.indicator_nonneg (fun n _ => weight_nonneg _ n) _)
    (fun p => Set.indicator_le_indicator_of_subset hS (fun n => weight_nonneg _ n) _) h2⟩

/-- **THEOREM.** No finite set of modes will do, whatever carries the matter. -/
theorem finite_never (hS : S.Finite) (K : Set ℕ) : ¬ CanAbsorb S K := fun h => canAbsorb_iff.1 h <| by
  have hF : {p : Nat.Primes | (p : ℕ) ∈ S}.Finite := hS.preimage Subtype.val_injective.injOn
  exact Thin.mono (K := S) ⟨0, one_pos, summable_of_ne_finset_zero (s := hF.toFinset) fun p hp =>
    Set.indicator_of_notMem (show (p : ℕ) ∉ S from fun h => hp (hF.mem_toFinset.2 h)) _⟩ Set.inter_subset_left

/-- **THEOREM** (a horizon couples to the whole). A horizon can absorb every kind of matter that the whole can absorb, exactly when the modes that
it does not couple to are thin. -/
theorem couples_to_all : (∀ K, CanAbsorb Set.univ K → CanAbsorb S K) ↔ Thin Sᶜ := by
  simp only [canAbsorb_iff, Set.univ_inter]
  constructor
  · intro h
    by_contra hS
    refine h Sᶜ hS ?_
    rw [Set.inter_compl_self]
    exact ⟨0, one_pos, by simp⟩
  · intro h K hK hSK
    exact hK ((hSK.union h).mono fun p hp => (em (p ∈ S)).imp (fun hs => ⟨hs, hp⟩) id)

/-! ## When a mode is exchanged -/

open MeasureTheory intervalIntegral Set

/-- Energy that crosses one ray of a horizon: how much at each value of the affine parameter, and a value after which there is none. -/
structure Falls where
  f : ℝ → ℝ
  b : ℝ
  cont : Continuous f
  nonneg : ∀ v, 0 ≤ f v
  after : ∀ v, b ≤ v → f v = 0

namespace Falls

variable (F : Falls)

/-- The energy that has still to cross at the cut `v`. -/
def left (v : ℝ) : ℝ := ∫ u in v..F.b, F.f u

/-- The heat still to come at the cut `v`: each bit of energy counts by how far beyond the cut it crosses. -/
def heat (v : ℝ) : ℝ := ∫ u in v..F.b, (u - v) * F.f u

theorem left_after {v : ℝ} (h : F.b ≤ v) : F.left v = 0 := by
  rw [left, integral_congr (g := fun _ => 0) fun u hu => F.after u (by rw [uIcc_of_ge h] at hu; exact hu.1)]; simp

theorem heat_after {v : ℝ} (h : F.b ≤ v) : F.heat v = 0 := by
  rw [heat, integral_congr (g := fun _ => 0) fun u hu => by
    simp [F.after u (by rw [uIcc_of_ge h] at hu; exact hu.1)]]; simp

theorem left_deriv (v : ℝ) : HasDerivAt F.left (-F.f v) v :=
  integral_hasDerivAt_left (F.cont.intervalIntegrable _ _) (F.cont.stronglyMeasurableAtFilter _ _) F.cont.continuousAt

theorem heat_eq (v : ℝ) : F.heat v = (∫ u in v..F.b, u * F.f u) - v * F.left v := by
  rw [heat, left, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub (f := fun u => u * F.f u)
    (g := fun u => v * F.f u) ((continuous_id.mul F.cont).intervalIntegrable _ _) ((continuous_const.mul F.cont).intervalIntegrable _ _)]
  exact integral_congr fun u _ => by simp [sub_mul]

/-- The heat still to come falls at the rate of the energy still to cross. -/
theorem heat_deriv (v : ℝ) : HasDerivAt F.heat (-F.left v) v := by
  have c : Continuous fun u => u * F.f u := continuous_id.mul F.cont
  have h := (integral_hasDerivAt_left (c.intervalIntegrable v F.b) (c.stronglyMeasurableAtFilter _ _) c.continuousAt).sub
    ((hasDerivAt_id v).mul (F.left_deriv v))
  refine (h.congr_deriv (by simp)).congr_of_eventuallyEq (.of_forall fun u => ?_)
  simpa using F.heat_eq u

/-- **THEOREM** (done when it has crossed). If the entropy still to come never costs more than the heat still to come, then once the last of the
energy has crossed there is none to come. -/
theorem done_when_crossed {c : ℝ} {R : ℝ → ℝ} (count : ∀ v, 0 ≤ R v) (second_law : ∀ v, R v ≤ c * F.heat v) {v : ℝ} (h : F.b ≤ v) : R v = 0 :=
  le_antisymm (by simpa [F.heat_after h] using second_law v) (count v)

/-- Two schedules that fall at the same rate and are both done after `b` are the same. -/
theorem same_of_rate {R Q : ℝ → ℝ} {r : ℝ → ℝ} (hR : ∀ v, HasDerivAt R (r v) v) (hQ : ∀ v, HasDerivAt Q (r v) v) (h : R F.b = Q F.b) :
    R = Q := by
  funext v
  have := is_const_of_deriv_eq_zero (f := R - Q) (fun u => ((hR u).sub (hQ u)).differentiableAt)
    (fun u => by simpa using ((hR u).sub (hQ u)).deriv) v F.b
  simp only [Pi.sub_apply, h, sub_self] at this
  linarith

/-- **THEOREM** (the schedule). No cut dissipates heat exactly when the entropy comes at each cut at `c` times the energy still to cross, and is all
there when the last of it has crossed. -/
theorem reversible_iff {c : ℝ} {R : ℝ → ℝ} :
    (∀ v, R v = c * F.heat v) ↔ (∀ v, HasDerivAt R (-(c * F.left v)) v) ∧ R F.b = 0 := by
  have hQ : ∀ v, HasDerivAt (fun v => c * F.heat v) (-(c * F.left v)) v := fun v => ((F.heat_deriv v).const_mul c).congr_deriv (by ring)
  refine ⟨fun h => ⟨fun v => (funext h : R = _) ▸ hQ v, by rw [h, F.heat_after le_rfl, mul_zero]⟩, fun h v => ?_⟩
  exact congrFun (F.same_of_rate h.1 hQ (by simp [h.2, F.heat_after le_rfl])) v

/-- **THEOREM** (ahead of the matter). Until the matter begins to cross, at `a`, the entropy gained since `v = 0` is `c` times all the energy times
`v`. In its own time, `v = exp (κ τ)`, that grows by `e` in each `1/κ`. -/
theorem grows_ahead {c a κ τ : ℝ} {R : ℝ → ℝ} (nothing_wasted : ∀ v, R v = c * F.heat v) (before : ∀ v, v ≤ a → F.f v = 0)
    (h : Real.exp (κ * τ) ≤ a) : R 0 - R (Real.exp (κ * τ)) = c * F.left 0 * Real.exp (κ * τ) := by
  set v := Real.exp (κ * τ)
  have z : ∀ g : ℝ → ℝ, ∫ u in (0 : ℝ)..v, g u * F.f u = 0 := fun g => by
    rw [integral_congr (g := fun _ => 0) fun u hu => by
      rw [uIcc_of_le (Real.exp_pos _).le] at hu; simp [before u (hu.2.trans h)]]; simp
  have c1 : Continuous fun u => u * F.f u := continuous_id.mul F.cont
  have e1 := integral_add_adjacent_intervals (c1.intervalIntegrable (μ := volume) 0 v) (c1.intervalIntegrable v F.b)
  have e2 := integral_add_adjacent_intervals (F.cont.intervalIntegrable (μ := volume) 0 v) (F.cont.intervalIntegrable v F.b)
  rw [z fun u => u, zero_add] at e1
  have z1 := z fun _ => 1
  simp only [one_mul] at z1
  rw [z1, zero_add] at e2
  rw [nothing_wasted, nothing_wasted, F.heat_eq, F.heat_eq, e1, left, left, e2]; ring

/-- The same matter, `E` times as much of it. -/
def times (E : ℝ) (hE : 0 ≤ E) : Falls where
  f v := E * F.f v
  b := F.b
  cont := continuous_const.mul F.cont
  nonneg v := mul_nonneg hE (F.nonneg v)
  after v h := by rw [F.after v h, mul_zero]

/-- **THEOREM** (the same for any amount). The fraction still to come at a cut does not depend on how much energy crosses. -/
theorem share_same {E : ℝ} (hE : 0 < E) (v w : ℝ) : (F.times E hE.le).heat v / (F.times E hE.le).heat w = F.heat v / F.heat w := by
  have h : ∀ v, (F.times E hE.le).heat v = E * F.heat v := fun v => by
    rw [heat, heat, ← intervalIntegral.integral_const_mul]; exact integral_congr fun u _ => by simp only [times]; ring
  rw [h, h, mul_div_mul_left _ _ hE.ne']

/-! ## Area -/

/-- **THEOREM** (focusing). Let the area `A` that a cut has still to gain be in proportion to the entropy still to come, `s` for each unit. Then no
cut dissipates heat, at `2π/ħ` for each unit of heat, exactly when the ray is focused as Einstein's equation says and its area is steady after the
last of the energy. -/
theorem focusing_iff {ħ s G : ℝ} (hħ : 0 < ħ) (hs : 0 < s) (hG : G = 1 / (4 * ħ * s)) {A A' : ℝ → ℝ} (hA : ∀ v, HasDerivAt A (A' v) v) :
    (∀ v, s * (A F.b - A v) = 2 * Real.pi / ħ * F.heat v) ↔ (∀ v, HasDerivAt A' (-(8 * Real.pi * G * F.f v)) v) ∧ A' F.b = 0 := by
  have k : 2 * Real.pi / ħ = s * (8 * Real.pi * G) := by rw [hG]; field_simp; norm_num
  have hR : ∀ v, HasDerivAt (fun v => s * (A F.b - A v)) (-(s * A' v)) v := fun v =>
    (((hA v).const_sub _).const_mul s).congr_deriv (by ring)
  have hL : ∀ v, HasDerivAt (fun v => 8 * Real.pi * G * F.left v) (-(8 * Real.pi * G * F.f v)) v := fun v =>
    ((F.left_deriv v).const_mul _).congr_deriv (by ring)
  rw [reversible_iff]
  constructor
  · rintro ⟨h, -⟩
    have e : A' = fun v => 8 * Real.pi * G * F.left v := funext fun v => mul_left_cancel₀ hs.ne' (by
      have := (hR v).unique (h v); rw [k] at this; linarith)
    exact ⟨fun v => e ▸ hL v, by simp [e, F.left_after le_rfl]⟩
  · rintro ⟨h, h0⟩
    have e := F.same_of_rate h hL (by simp [h0, F.left_after le_rfl])
    exact ⟨fun v => (hR v).congr_deriv (by rw [e, k]; ring), by simp⟩

/-- **THEOREM** (steady at the end). An area that is focused by the energy that crosses, never shrinks and stays finite, is steady after the last
of the energy. -/
theorem steady_after {g : ℝ} {A A' : ℝ → ℝ} (hA : ∀ v, HasDerivAt A (A' v) v) (focused : ∀ v, HasDerivAt A' (-(g * F.f v)) v)
    (never_shrinks : Monotone A) {M : ℝ} (finite : ∀ v, A v ≤ M) : A' F.b = 0 := by
  have h0 : 0 ≤ A' F.b := (hA F.b).deriv ▸ never_shrinks.deriv_nonneg
  by_contra hne
  have hp : 0 < A' F.b := lt_of_le_of_ne h0 (Ne.symm hne)
  have flat : ∀ v, F.b ≤ v → A' v = A' F.b := fun v hv =>
    constant_of_has_deriv_right_zero (fun u _ => (focused u).continuousAt.continuousWithinAt)
      (fun u hu => ((focused u).congr_deriv (by rw [F.after u hu.1, mul_zero, neg_zero])).hasDerivWithinAt) v ⟨hv, le_rfl⟩
  have line : ∀ v, F.b ≤ v → A v = A F.b + A' F.b * (v - F.b) := fun v hv => by
    have := constant_of_has_deriv_right_zero (f := fun u => A u - A' F.b * (u - F.b)) (a := F.b) (b := v)
      (fun u _ => ((hA u).sub (((hasDerivAt_id u).sub_const F.b).const_mul _)).continuousAt.continuousWithinAt)
      (fun u hu => (((hA u).sub (((hasDerivAt_id u).sub_const F.b).const_mul _)).congr_deriv (by rw [flat u hu.1]; ring)).hasDerivWithinAt)
      v ⟨hv, le_rfl⟩
    simp only [sub_self, mul_zero, sub_zero] at this
    linarith
  have hM := finite F.b
  have := finite (F.b + (M - A F.b + 1) / A' F.b)
  rw [line _ (by have : 0 ≤ (M - A F.b + 1) / A' F.b := div_nonneg (by linarith) h0; linarith), add_sub_cancel_left, mul_div_cancel₀ _ hp.ne'] at this
  linarith

end Falls

end

end DimensionalUnification.HorizonCoupling

#print axioms DimensionalUnification.HorizonCoupling.uncoupled_produces_entropy
#print axioms DimensionalUnification.HorizonCoupling.uncoupled_share
#print axioms DimensionalUnification.HorizonCoupling.one_quantum
#print axioms DimensionalUnification.HorizonCoupling.canAbsorb_iff
#print axioms DimensionalUnification.HorizonCoupling.finite_never
#print axioms DimensionalUnification.HorizonCoupling.couples_to_all
#print axioms DimensionalUnification.HorizonCoupling.Falls.done_when_crossed
#print axioms DimensionalUnification.HorizonCoupling.Falls.reversible_iff
#print axioms DimensionalUnification.HorizonCoupling.Falls.grows_ahead
#print axioms DimensionalUnification.HorizonCoupling.Falls.share_same
#print axioms DimensionalUnification.HorizonCoupling.Falls.focusing_iff
#print axioms DimensionalUnification.HorizonCoupling.Falls.steady_after
