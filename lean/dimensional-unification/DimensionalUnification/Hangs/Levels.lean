import DimensionalUnification.Hangs.WholeCut

/-!
# The energy levels of the whole, and the entropy bound on a view of them

`WholeCut` cuts a state of the phases of all the prime modes. The energy levels are waves over those phases. The level `n` has as its winding number
on each prime's circle the power of that prime in `n`. So a level is a whole number, the product of the primes that are excited.

* `level_flow`: the whole's own evolution multiplies the level `n` by a phase, at the frequency `log n`. So its energy is `log n` (premise 4; the
  primon gas of Julia 1990 and Spector 1990). Nothing is put in.
* `level_mul`: independent excitations multiply.
* `level_orthonormal`: different levels are orthogonal. The proof is the evolution itself. It is unitary and gives two levels different phases, so
  their overlap can only be zero.
* `mem_states`: the levels with energy at most `E` are the whole numbers up to `e^E`.
* `entropy_le_most`: take the reduced state of any wave on those levels. They may interfere, and the unseen side may have any dimension. Its entropy
  is at most `most E = log ⌊e^E⌋`. `most_reached`: and some wave reaches that. So the limit in `Cut` is worked out here, not assumed.
* `most_log`, `most_log_mul`, `most_mono`: at the whole's own energies the limit is the energy, exactly. It adds over independent excitations and
  never falls when the energy grows. `WholeReadings` assumed both of these of area.
* `tendsto_most`: at any energy `E ≥ 0`, many independent excitations hold `E` each.
* `finite_part_holds_none`: **the infinite whole is needed.** Take only finitely many of the primes. The share of the energy that they can hold as
  entropy goes to zero. So no finite part of the whole gives a limit that keeps up with energy.

`Temperature` puts this limit at a horizon.

**What is taken.** That the winding numbers are never negative (premise 4: each mode is excited or it is not, and energy is not negative). Negative
winding numbers too would give every positive fraction, with energy of either sign.
-/

namespace DimensionalUnification.Levels

open MeasureTheory Matrix Filter Topology
open DimensionalUnification.Whole DimensionalUnification.S0
open scoped ComplexConjugate ComplexOrder

noncomputable section

/-! ## The levels as waves -/

/-- The primes that divide `n`. -/
def primesOf (n : ℕ) : Finset Nat.Primes := n.primeFactors.subtype Nat.Prime

theorem mem_primesOf {n : ℕ} {p : Nat.Primes} : p ∈ primesOf n ↔ (p : ℕ) ∈ n.primeFactors := Finset.mem_subtype

/-- **The level `n` as a wave over the phases of all the prime modes.** -/
def level (n : ℕ) : C(State, ℂ) :=
  ∏ p ∈ primesOf n, (fourier (n.factorization p : ℤ)).comp ⟨fun θ : State => θ p, continuous_apply p⟩

theorem level_apply (n : ℕ) (θ : State) : level n θ = ∏ p ∈ primesOf n, fourier (n.factorization p : ℤ) (θ p) := by
  simp [level, ContinuousMap.prod_apply]

theorem level_eq {n : ℕ} {s : Finset Nat.Primes} (h : primesOf n ⊆ s) (θ : State) :
    level n θ = ∏ p ∈ s, fourier (n.factorization p : ℤ) (θ p) := by
  rw [level_apply]
  refine Finset.prod_subset h fun p _ hp => ?_
  rw [mem_primesOf, ← Nat.support_factorization, Finsupp.notMem_support_iff] at hp
  rw [hp, Nat.cast_zero, fourier_zero]

/-- Independent excitations multiply. -/
theorem level_mul {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (θ : State) : level (m * n) θ = level m θ * level n θ := by
  classical
  have h : primesOf (m * n) ⊆ primesOf m ∪ primesOf n := fun p hp => by
    rw [mem_primesOf, Nat.primeFactors_mul hm hn, Finset.mem_union] at hp
    rwa [Finset.mem_union, mem_primesOf, mem_primesOf]
  rw [level_eq h, level_eq Finset.subset_union_left, level_eq Finset.subset_union_right, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p _ => ?_
  rw [Nat.factorization_mul hm hn, Finsupp.add_apply, Nat.cast_add, fourier_add]

theorem fourier_add_point (k : ℤ) (x y : ModePhase) : fourier k (x + y) = fourier k x * fourier k y := by
  simp only [fourier_apply, smul_add, AddCircle.toCircle_add, Circle.coe_mul]

theorem level_add (n : ℕ) (θ φ : State) : level n (θ + φ) = level n θ * level n φ := by
  simp only [level_apply, Pi.add_apply, fourier_add_point, Finset.prod_mul_distrib]

theorem level_norm (n : ℕ) (θ : State) : level n θ * conj (level n θ) = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, level_apply, norm_prod, Finset.prod_eq_one fun p _ => ?_]
  · simp
  · rw [fourier_apply]; exact Circle.norm_coe _

/-- **The evolution multiplies the level `n` by a phase, at the frequency `log n`.** -/
theorem level_flow {n : ℕ} (hn : n ≠ 0) (t : ℝ) : level n (flow t) = Complex.exp (t * Real.log n * Complex.I) := by
  have hlog : (Real.log n : ℝ) = ∑ p ∈ primesOf n, (n.factorization p : ℝ) * Real.log (p : ℕ) := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hn]
    rw [Finsupp.prod, Nat.support_factorization, Nat.cast_prod, Real.log_prod fun p hp => by
      have := (Nat.prime_of_mem_primeFactors hp).pos
      positivity]
    simp only [Nat.cast_pow, Real.log_pow]
    exact (Finset.sum_subtype_of_mem (fun p : ℕ => (n.factorization p : ℝ) * Real.log p)
      fun p hp => Nat.prime_of_mem_primeFactors hp).symm
  rw [level_apply, hlog, Complex.ofReal_sum, Finset.mul_sum, Finset.sum_mul, Complex.exp_sum]
  refine Finset.prod_congr rfl fun p _ => ?_
  rw [flow, fourier_coe_apply]
  congr 1
  have := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp

/-- **Different levels are orthogonal.** -/
theorem level_orthonormal {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    ∫ θ, level m θ * conj (level n θ) ∂haar = if m = n then 1 else 0 := by
  split_ifs with h
  · subst h
    simp [level_norm]
  · set I := ∫ θ, level m θ * conj (level n θ) ∂haar with hI
    have hd : Real.log m - Real.log n ≠ 0 := sub_ne_zero.mpr fun e =>
      h (Nat.cast_injective (Real.log_injOn_pos (Set.mem_Ioi.mpr (Nat.cast_pos.mpr hm.bot_lt)) (Set.mem_Ioi.mpr (Nat.cast_pos.mpr hn.bot_lt)) e))
    -- half a turn of one against the other
    set t := Real.pi / (Real.log m - Real.log n) with ht
    have turn : level m (flow t) * conj (level n (flow t)) = -1 := by
      rw [level_flow hm, level_flow hn, ← Complex.exp_conj, ← Complex.exp_add, ← Complex.exp_pi_mul_I]
      congr 1
      simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
      have : (t : ℂ) * (Real.log m - Real.log n) = Real.pi := by
        rw [← Complex.ofReal_sub, ← Complex.ofReal_mul, ht, div_mul_cancel₀ _ hd]
      linear_combination Complex.I * this
    have move : I = -1 * I := by
      conv_lhs => rw [hI, ← integral_add_left_eq_self _ (flow t)]
      rw [hI, ← integral_const_mul]
      refine integral_congr_ae (.of_forall fun θ => ?_)
      simp only [level_add, map_mul]
      linear_combination (level m θ * conj (level n θ)) * turn
    linear_combination move / 2

/-! ## The states up to an energy -/

/-- The levels of the whole with energy at most `E`. -/
def states (E : ℝ) : Finset ℕ := Finset.Icc 1 ⌊Real.exp E⌋₊

theorem mem_states {E : ℝ} {n : ℕ} : n ∈ states E ↔ 0 < n ∧ Real.log n ≤ E := by
  rw [states, Finset.mem_Icc, Nat.succ_le_iff]
  refine and_congr_right fun hn => ?_
  rw [Nat.le_floor_iff (Real.exp_pos E).le, Real.log_le_iff_le_exp (Nat.cast_pos.mpr hn)]

/-- The most entropy that the whole can hold with energy at most `E`. -/
def most (E : ℝ) : ℝ := Real.log (states E).card

theorem card_states (E : ℝ) : (states E).card = ⌊Real.exp E⌋₊ := by simp [states]

theorem one_le_floor {E : ℝ} (hE : 0 ≤ E) : 1 ≤ ⌊Real.exp E⌋₊ :=
  (Nat.one_le_floor_iff _).mpr (Real.one_le_exp hE)

/-- **The most that the whole can hold is its energy.** -/
theorem most_log {n : ℕ} (hn : 0 < n) : most (Real.log n) = Real.log n := by
  rw [most, card_states, Real.exp_log (Nat.cast_pos.mpr hn), Nat.floor_natCast]

/-- It adds over independent excitations. -/
theorem most_log_mul {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    most (Real.log (m * n : ℕ)) = most (Real.log m) + most (Real.log n) := by
  rw [most_log (Nat.mul_pos hm hn), most_log hm, most_log hn, Nat.cast_mul,
    Real.log_mul (Nat.cast_ne_zero.mpr hm.ne') (Nat.cast_ne_zero.mpr hn.ne')]

/-- It never falls when the energy grows. -/
theorem most_mono {E F : ℝ} (hE : 0 ≤ E) (h : E ≤ F) : most E ≤ most F := by
  rw [most, most, card_states, card_states]
  exact Real.log_le_log (Nat.cast_pos.mpr (one_le_floor hE)) (Nat.cast_le.mpr (Nat.floor_mono (Real.exp_le_exp.mpr h)))

theorem most_le {E : ℝ} (hE : 0 ≤ E) : most E ≤ E := by
  rw [most, card_states, Real.log_le_iff_le_exp (Nat.cast_pos.mpr (one_le_floor hE))]
  exact Nat.floor_le (Real.exp_pos E).le

/-- Between the whole's own energies it falls short by less than `log 2`. -/
theorem le_most {E : ℝ} (hE : 0 ≤ E) : E - Real.log 2 ≤ most E := by
  have h1 : (1 : ℝ) ≤ ⌊Real.exp E⌋₊ := by exact_mod_cast one_le_floor hE
  have h2 := Nat.lt_floor_add_one (Real.exp E)
  rw [most, card_states, sub_le_iff_le_add, ← Real.log_mul (by linarith) two_ne_zero, Real.le_log_iff_exp_le (by linarith)]
  linarith

/-- **Many independent excitations of energy `E` hold `E` each.** -/
theorem tendsto_most {E : ℝ} (hE : 0 ≤ E) : Tendsto (fun N : ℕ => most (N * E) / N) atTop (𝓝 E) := by
  have low : Tendsto (fun N : ℕ => E - Real.log 2 / N) atTop (𝓝 E) := by
    simpa using tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat (Real.log 2))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' low tendsto_const_nhds ?_ ?_ <;>
    filter_upwards [eventually_gt_atTop 0] with N hN
  · have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    rw [le_div_iff₀ hN', sub_mul, div_mul_cancel₀ _ hN'.ne', mul_comm E]
    exact le_most (mul_nonneg hN'.le hE)
  · have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    rw [div_le_iff₀ hN', mul_comm E]
    exact most_le (mul_nonneg hN'.le hE)

/-! ## The entropy bound -/

theorem card_pos {E : ℝ} (hE : 0 ≤ E) : (0 : ℝ) < (states E).card := by
  rw [card_states]
  exact Nat.cast_pos.mpr (one_le_floor hE)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {E : ℝ}

/-- What the view falls short of, against equal shares. -/
theorem shortfall_equal (ψ : states E → H) (h1 : (Cut.seen ψ).trace = 1) :
    Cut.shortfall (Cut.seen_posSemidef ψ).isHermitian (fun _ => ((states E).card : ℝ)⁻¹) =
      most E - Cut.entropy (Cut.seen_posSemidef ψ).isHermitian := by
  have h : ∑ j, (Cut.seen ψ j j).re = 1 := by rw [← Complex.re_sum]; exact congrArg Complex.re h1
  rw [Cut.shortfall, ← Finset.sum_mul, h, Real.log_inv, one_mul, neg_neg, most]

/-- **No view of the levels up to `E` holds more than `most E`**, whatever the wave, however the levels interfere. -/
theorem entropy_le_most (hE : 0 ≤ E) (ψ : states E → H) (h1 : (Cut.seen ψ).trace = 1) :
    Cut.entropy (Cut.seen_posSemidef ψ).isHermitian ≤ most E := by
  have hN := card_pos hE
  have := Cut.shortfall_nonneg (h := (Cut.seen_posSemidef ψ).isHermitian) (Cut.seen_posSemidef ψ)
    (by rw [← Complex.re_sum]; exact congrArg Complex.re h1) (fun _ => inv_pos.mpr hN) (by simp [hN.ne'])
  rw [shortfall_equal ψ h1] at this
  linarith

/-- **And some wave reaches it**: each level seen goes with an orthogonal state of its own on the unseen side. -/
theorem most_reached (hE : 0 ≤ E) {e : states E → H} (he : Orthonormal ℂ e) : ∃ ψ : states E → H,
    (Cut.seen ψ).trace = 1 ∧ Cut.entropy (Cut.seen_posSemidef ψ).isHermitian = most E := by
  have hN := card_pos hE
  set ψ := Cut.paired e fun _ => ((states E).card : ℝ)⁻¹
  have hs : Cut.seen ψ = diagonal fun _ => ((((states E).card : ℝ)⁻¹ : ℝ) : ℂ) := Cut.seen_paired he fun _ => (inv_pos.mpr hN).le
  have h1 : (Cut.seen ψ).trace = 1 := by
    rw [hs, trace_diagonal]
    simpa using mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.cast_ne_zero.mp hN.ne') : ((states E).card : ℂ) ≠ 0)
  refine ⟨ψ, h1, le_antisymm (entropy_le_most hE ψ h1) ?_⟩
  have := Cut.shortfall_le (h := (Cut.seen_posSemidef ψ).isHermitian) (Cut.seen_posSemidef ψ)
    (by rw [← Complex.re_sum]; exact congrArg Complex.re h1) fun _ : states E => inv_pos.mpr hN
  have h2 : ∑ j, ((Cut.seen ψ * Cut.seen ψ) j j).re / ((states E).card : ℝ)⁻¹ = 1 := by
    simp only [hs, diagonal_mul_diagonal, diagonal_apply_eq, ← Complex.ofReal_mul, Complex.ofReal_re,
      mul_div_cancel_right₀ _ (inv_pos.mpr hN).ne', Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul,
      mul_inv_cancel₀ hN.ne']
  rw [shortfall_equal ψ h1, h2] at this
  linarith

/-! ## A finite part of the whole -/

/-- The states with energy at most `E` in which only primes of `S` are excited. -/
def statesOf (S : Finset ℕ) (E : ℝ) : Finset ℕ := (states E).filter fun n => n.primeFactors ⊆ S

/-- There are few of them: each prime is excited at most `E / log 2` times. -/
theorem card_statesOf_le (S : Finset ℕ) (E : ℝ) : (statesOf S E).card ≤ (⌊E / Real.log 2⌋₊ + 1) ^ S.card := by
  have h2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hmaps : ∀ n ∈ statesOf S E, (fun p : S => n.factorization p) ∈
      Fintype.piFinset fun _ : S => Finset.range (⌊E / Real.log 2⌋₊ + 1) := fun n hn => by
    rw [Fintype.mem_piFinset]
    intro p
    obtain ⟨hn1, -⟩ := Finset.mem_filter.mp hn
    obtain ⟨hpos, hE⟩ := mem_states.mp hn1
    rw [Finset.mem_range, Nat.lt_succ_iff]
    by_cases hp : (p : ℕ).Prime
    · refine Nat.le_floor ?_
      rw [le_div_iff₀ h2]
      have h1 : 2 ^ n.factorization p ≤ n :=
        (Nat.pow_le_pow_left hp.two_le _).trans (Nat.ordProj_le p hpos.ne')
      refine le_trans ?_ hE
      rw [← Real.log_pow]
      exact Real.log_le_log (by positivity) (by exact_mod_cast h1)
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  have hinj : Set.InjOn (fun n : ℕ => fun p : S => n.factorization p) (statesOf S E) := fun m hm n hn h => by
    obtain ⟨hm1, hmS⟩ := Finset.mem_filter.mp hm
    obtain ⟨hn1, hnS⟩ := Finset.mem_filter.mp hn
    refine Nat.eq_of_factorization_eq (mem_states.mp hm1).1.ne' (mem_states.mp hn1).1.ne' fun p => ?_
    by_cases hp : p ∈ S
    · exact congrFun h ⟨p, hp⟩
    · rw [Finsupp.notMem_support_iff.mp fun hx => hp (hmS hx), Finsupp.notMem_support_iff.mp fun hx => hp (hnS hx)]
  have := Finset.card_le_card_of_injOn _ hmaps hinj
  simpa using this

/-- **No finite part of the whole will do.** The share of its energy that it can hold as entropy goes to zero. -/
theorem finite_part_holds_none (S : Finset ℕ) :
    Tendsto (fun E : ℝ => Real.log (statesOf S E).card / E) atTop (𝓝 0) := by
  have h2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have up : Tendsto (fun E : ℝ => S.card * (Real.log (E / Real.log 2 + 1) / E)) atTop (𝓝 0) := by
    have hx : Tendsto (fun E : ℝ => E / Real.log 2 + 1) atTop atTop :=
      tendsto_atTop_add_const_right _ _ (tendsto_id.atTop_div_const h2)
    have h := ((Real.tendsto_pow_log_div_mul_add_atTop (Real.log 2) (-Real.log 2) 1 h2.ne').comp hx).const_mul (S.card : ℝ)
    rw [mul_zero] at h
    refine h.congr fun E => ?_
    have e : Real.log 2 * (E / Real.log 2 + 1) + -Real.log 2 = E := by field_simp; ring
    simp only [Function.comp, pow_one, e]
  refine squeeze_zero' ?_ ?_ up <;> filter_upwards [eventually_gt_atTop 0] with E hE
  · exact div_nonneg (Real.log_natCast_nonneg _) hE.le
  · have hq : 0 ≤ E / Real.log 2 := (div_pos hE h2).le
    rw [← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ hE.le
    rcases Nat.eq_zero_or_pos (statesOf S E).card with h0 | h0
    · rw [h0, Nat.cast_zero, Real.log_zero]
      exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by linarith))
    · rw [← Real.log_pow]
      refine Real.log_le_log (Nat.cast_pos.mpr h0) ((Nat.cast_le.mpr (card_statesOf_le S E)).trans ?_)
      push_cast
      gcongr
      exact Nat.floor_le hq

end

end DimensionalUnification.Levels

#print axioms DimensionalUnification.Levels.level_flow
#print axioms DimensionalUnification.Levels.level_orthonormal
#print axioms DimensionalUnification.Levels.entropy_le_most
#print axioms DimensionalUnification.Levels.most_reached
#print axioms DimensionalUnification.Levels.most_log
#print axioms DimensionalUnification.Levels.tendsto_most
#print axioms DimensionalUnification.Levels.finite_part_holds_none
