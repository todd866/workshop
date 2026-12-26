import DimensionalUnification.Core.Heat
import DimensionalUnification.Hangs.BeatTicks

/-!
# Alignment: when a visit by the whole registers (premise 20)

"Waves in an infinite-dimensional space have to line up at some point if they are to create any kind of structure. When they do line up,
there can be sufficient energy for energy transfer to happen in the spacetime record: enough to erase a bit." (Premise 20.)

A record reads `d` modes of the whole, `p`. Take any `N` others, `q`. Each is a unit wave `e^{iθ}`, and what they carry together is
`collective`, the energy `|Σ e^{iθ_j}|² / N` of their normalised sum. The `N` waves hold `N` in all, so it is never more (`collective_le`).

**From the whole.**
* `aligned_visit`: at arbitrarily large `t`, at one value of it, the record is in any combination `c` and the `q` carry more than any `E < N`. This
  holds for every choice of `N` distinct modes outside the record. It is Kronecker's density, on the record's modes and these together.
* So if a visit registers when the `q` carry at least `E` (`Registers`), every combination is registered (`visitRegisters`).
* `kT_eq_one`, `bath_mean`: any other modes `b`, as a bath, carry `1` on average, over the states of the whole and along its evolution. The cross
  terms vanish because the modes are distinct.
* `enough_eq`: a bit costs `kT log 2` (`erase_bit`, the second law). Let only what is above the bath's mean be free to pass. Then the energy that is
  enough is `kT (1 + log 2) = 1 + log 2`. One mode never carries it (`two_le`), and any two do at some visit to every combination, wherever the bath
  stands (`aligned_visit_bath`). Without that condition one mode would register at every `t` (`one_registers`), and nothing would need to line up.
* `selects`: for `0 < E < 2`, two modes register at some visits to each combination and not at others.
* `exact_two`: a registration at an exact alignment away from the fold has exactly two modes, and every two modes have one (`pair_registers`). Near
  an alignment any `N ≥ 2` will do.

**Not from the whole.** Above `E = N` nothing registers (`never_registers`), by the triangle inequality. At `E = N`, for `N ≥ 3`, only the
fold does (`edge_registers_iff`), because the frequencies `log p` are independent.

**Assumed.** That a visit registers when the `q` carry enough. That the bath's mean is its `kT`, and that only the excess over it can pass.
That the record couples to the sum of the `q` with weight `1/N`.
-/

namespace DimensionalUnification.Alignment

open Complex Function Set MeasureTheory Filter DimensionalUnification.Whole DimensionalUnification.PrimePairs
open scoped Topology

noncomputable section

/-- The unit wave of a phase, `e^{iθ}`. -/
def unit (θ : ModePhase) : ℂ := (θ.toCircle : ℂ)

/-- The energy that `N` modes carry together. -/
def collective {N : ℕ} (θ : Fin N → ModePhase) : ℝ := ‖∑ j, unit (θ j)‖ ^ 2 / N

theorem continuous_collective {N : ℕ} : Continuous (collective (N := N)) := by
  unfold collective unit
  fun_prop

theorem unit_coe (x : ℝ) : unit (x : ModePhase) = Complex.exp (x * Complex.I) := by
  simp [unit, AddCircle.toCircle_apply_mk, Circle.coe_exp]

theorem unit_mul_conj (θ : ModePhase) : unit θ * starRingEnd ℂ (unit θ) = 1 := by
  rw [Complex.mul_conj']; simp [unit]

/-- **THEOREM.** Together the modes carry at most what they hold. -/
theorem collective_le {N : ℕ} (θ : Fin N → ModePhase) : collective θ ≤ N := by
  have h : ‖∑ j, unit (θ j)‖ ≤ N := (norm_sum_le _ _).trans (by simp [unit])
  exact div_le_of_le_mul₀ (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by nlinarith [norm_nonneg (∑ j, unit (θ j))])

theorem collective_zero (N : ℕ) : collective (0 : Fin N → ModePhase) = N := by
  simp [collective, unit, sq, mul_self_div_self]

theorem collective_one (θ : Fin 1 → ModePhase) : collective θ = 1 := by simp [collective, unit]

/-- **Two modes carry `1 + cos` of the lead of one over the other.** -/
theorem pair_energy (x y : ℝ) : collective ![(x : ModePhase), (y : ModePhase)] = 1 + Real.cos (y - x) := by
  have h : ‖∑ j, unit (![(x : ModePhase), (y : ModePhase)] j)‖ ^ 2 = 2 + 2 * Real.cos (y - x) := by
    rw [Fin.sum_univ_two]
    change ‖unit (x : ModePhase) + unit (y : ModePhase)‖ ^ 2 = _
    rw [unit_coe, unit_coe, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Real.cos_sub]
    nlinarith [Real.sin_sq_add_cos_sq x, Real.sin_sq_add_cos_sq y]
  rw [collective, h]
  push_cast
  ring

/-! ## What the whole visits -/

variable {d M N : ℕ} {L : Fin d → ℕ} [∀ X, NeZero (L X)] {p : Fin d → Nat.Primes} {q : Fin N → Nat.Primes} {b : Fin M → Nat.Primes}

/-- **THEOREM** (joint visit). At arbitrarily large `t`, at one value of it, the record is in `c` and the modes `q` are in any open set `U`. -/
theorem joint_visit (hp : Injective p) (hq : Injective q) (hpq : ∀ X j, p X ≠ q j) {U : Set (Fin N → ModePhase)} (hU : IsOpen U)
    (hne : U.Nonempty) (c : Phase L) (a : ℝ) : ∃ t > a, Visits p c t ∧ reading q t ∈ U := by
  let A : Set (Fin (d + N) → ModePhase) := {x | (fun X => x (Fin.castAdd N X)) ∈ window L c ∧ (fun j => x (Fin.natAdd d j)) ∈ U}
  have hA : IsOpen A := ((isOpen_set_pi finite_univ fun _ _ => isOpen_arc _ _).preimage (by fun_prop)).inter (hU.preimage (by fun_prop))
  obtain ⟨w, hw⟩ : (window L c).Nonempty := univ_pi_nonempty_iff.2 fun X => arc_nonempty (c X)
  obtain ⟨u, hu⟩ := hne
  obtain ⟨_, ⟨t, ht, rfl⟩, hx⟩ := (dense_reading (Fin.append_injective_iff.2 ⟨hp, hq, hpq⟩) (a + 1)).exists_mem_open hA
    ⟨Fin.append w u, by simpa [A] using hw, by simpa [A] using hu⟩
  refine ⟨t, by simp only [mem_Ici] at ht; linarith, ?_, ?_⟩
  · have h := hx.1; simp only [reading, Fin.append_left] at h; exact h
  · have h := hx.2; simp only [reading, Fin.append_right] at h; exact h

/-- **THEOREM** (aligned visit). At arbitrarily large `t`, at one value of it, the record is in `c` and the `q` carry more than `E`. -/
theorem aligned_visit (hp : Injective p) (hq : Injective q) (hpq : ∀ X j, p X ≠ q j) {E : ℝ} (hE : E < N) (c : Phase L) (a : ℝ) :
    ∃ t > a, Visits p c t ∧ E < collective (reading q t) :=
  joint_visit hp hq hpq (isOpen_lt continuous_const continuous_collective) ⟨0, by simpa [collective_zero] using hE⟩ c a

/-- **Assumed** (premise 20): at `t` the modes `q` register when they carry at least `E`, "enough to erase a bit". -/
def Registers (q : Fin N → Nat.Primes) (E t : ℝ) : Prop := E ≤ collective (reading q t)

/-- The combinations that are visited after `a` at values of `t` where `q` registers. -/
def registered (p : Fin d → Nat.Primes) (L : Fin d → ℕ) (q : Fin N → Nat.Primes) (E a : ℝ) : Set (Phase L) :=
  {c | ∃ t > a, Visits p c t ∧ Registers q E t}

/-- **THEOREM.** For `E < N` every combination is registered, at some `t`. Not at every visit: `selects`. -/
theorem visitRegisters (hp : Injective p) (hq : Injective q) (hpq : ∀ X j, p X ≠ q j) {E : ℝ} (hE : E < N) (a : ℝ) :
    BeatTicks.VisitRegisters p (registered p L q E a) a := fun c _ => by
  obtain ⟨t, ht, hv, he⟩ := aligned_visit hp hq hpq hE c a
  exact ⟨t, ht, hv, he.le⟩

/-- **THEOREM.** So what is registered shares its separations. -/
theorem registered_shared {T : ℕ} [NeZero T] (hp : Injective p) (hq : Injective q) (hpq : ∀ X j, p X ≠ q j) {E : ℝ} (hE : E < N)
    (a : ℝ) : S6b.SeparationsShared (registered p (fun _ => T) q E a) T :=
  BeatTicks.shared_of_visitRegisters hp (visitRegisters hp hq hpq hE a)

/-- **THEOREM** (the threshold selects). For `0 < E < 2`, two modes register at some visits to each combination, and not at others. -/
theorem selects (hp : Injective p) {q : Fin 2 → Nat.Primes} (hq : Injective q) (hpq : ∀ X j, p X ≠ q j) {E : ℝ} (h0 : 0 < E) (h2 : E < 2)
    (c : Phase L) (a : ℝ) : (∃ t > a, Visits p c t ∧ Registers q E t) ∧ ∃ t > a, Visits p c t ∧ ¬ Registers q E t := by
  refine ⟨(aligned_visit hp hq hpq (by exact_mod_cast h2) c a).imp fun _ h => ⟨h.1, h.2.1, h.2.2.le⟩, ?_⟩
  obtain ⟨t, ht, hv, he⟩ := joint_visit hp hq hpq (isOpen_lt continuous_collective continuous_const)
    ⟨![((0 : ℝ) : ModePhase), ((Real.pi : ℝ) : ModePhase)], show collective _ < E by rw [pair_energy]; simpa using h0⟩ c a
  exact ⟨t, ht, hv, not_le.2 he⟩

/-! ## At the ceiling and above it -/

/-- **THEOREM.** Above `N` no `t` registers. -/
theorem never_registers (q : Fin N → Nat.Primes) {E : ℝ} (hE : (N : ℝ) < E) (t : ℝ) : ¬ Registers q E t :=
  fun h => (h.trans (collective_le _)).not_gt hE

theorem unit_flow (t : ℝ) (q : Nat.Primes) : unit (flow t q) = starRingEnd ℂ (signal q t) := by
  rw [flow, unit_coe, signal, ← Complex.exp_conj, map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I, neg_mul_neg]

/-- **THEOREM** (exact alignment only at the fold). Three or more modes carry all they hold only when the whole is at its fold. -/
theorem collective_eq_iff (hN : 3 ≤ N) (hq : Injective q) (t : ℝ) : collective (reading q t) = N ↔ t = 0 := by
  refine ⟨fun h => by_contra fun ht => ?_, fun h => ?_⟩
  · have hN' : (N : ℝ) ≠ 0 := by positivity
    have hi : ‖∑ j, unit (reading q t j)‖ ^ 2 = (N : ℝ) ^ 2 := by rw [collective, div_eq_iff hN'] at h; rw [h]; ring
    have hn : ‖∑ j, unit (reading q t j)‖ = ∑ j : Fin N, ‖unit (reading q t j)‖ := by
      simpa [unit] using (pow_left_inj₀ (norm_nonneg _) (Nat.cast_nonneg _) two_ne_zero).1 hi
    have ray := (norm_sum_eq_iff_pairwise_sameRay (s := Finset.univ)).1 hn
    have eq : ∀ i j : Fin N, signal (q i) t = signal (q j) t := fun i j => by
      by_cases hij : i = j
      · rw [hij]
      have := (sameRay_iff_of_norm_eq (by simp [unit])).1
        (ray (Finset.mem_coe.2 (Finset.mem_univ i)) (Finset.mem_coe.2 (Finset.mem_univ j)) hij)
      simpa [reading, unit_flow] using congrArg (starRingEnd ℂ) this
    have ne : ∀ {i j : Fin N}, i ≠ j → ((q i : ℕ)) ≠ q j := fun h e => h (hq (Subtype.ext e))
    exact no_triple_aligns (q ⟨0, by omega⟩).2 (q ⟨1, by omega⟩).2 (q ⟨2, by omega⟩).2 (ne (by simp)) (ne (by simp)) (ne (by simp)) ht
      ⟨eq _ _, eq _ _⟩
  · have : reading q t = 0 := by funext j; simp [reading, h, flow_zero]
    rw [this, collective_zero]

/-- **THEOREM** (the edge). If `E = N` and `N ≥ 3`, only the fold registers. -/
theorem edge_registers_iff (hN : 3 ≤ N) (hq : Injective q) (t : ℝ) : Registers q N t ↔ t = 0 := by
  rw [← collective_eq_iff hN hq]
  exact ⟨fun h => le_antisymm (collective_le _) h, fun h => h.ge⟩

/-! ## The bath's temperature is the whole's own mean -/

/-- What the modes `b` carry, on a state of the whole. -/
def collectiveOn (b : Fin M → Nat.Primes) : C(State, ℂ) :=
  ⟨fun x => (collective (fun j => x (b j)) : ℂ), Complex.continuous_ofReal.comp
    (continuous_collective.comp (continuous_pi fun _ => continuous_apply _))⟩

/-- The bath's temperature: the mean of what its modes `b` carry, over the whole. -/
def kT (b : Fin M → Nat.Primes) : ℝ := (∫ x, collectiveOn b x ∂haar).re

/-- Phase-shifting one of two modes by `π` leaves the whole as it is, and changes the sign of the cross term. -/
theorem integral_cross (hb : Injective b) {i j : Fin M} (hij : i ≠ j) :
    ∫ x, unit (x (b i)) * starRingEnd ℂ (unit (x (b j))) ∂haar = 0 := by
  classical
  have h := integral_add_left_eq_self (μ := haar) (fun x : State => unit (x (b i)) * starRingEnd ℂ (unit (x (b j))))
    (Function.update 0 (b i) ((Real.pi : ℝ) : ModePhase))
  have half : ∀ θ, unit (((Real.pi : ℝ) : ModePhase) + θ) = -unit θ := fun θ => by
    rw [unit, AddCircle.toCircle_add, Circle.coe_mul, ← unit, unit_coe, Complex.exp_pi_mul_I, neg_one_mul, unit]
  simp only [Pi.add_apply, Function.update_self, Function.update_of_ne (fun e => hij (hb e).symm : b j ≠ b i), Pi.zero_apply, zero_add,
    half, neg_mul, integral_neg] at h
  linear_combination -(1 / 2 : ℂ) * h

/-- **THEOREM.** Distinct modes carry `1` on average over the whole, however many they are. -/
theorem integral_collectiveOn [NeZero M] (hb : Injective b) : ∫ x, collectiveOn b x ∂haar = 1 := by
  have hint : ∀ i j, Integrable (fun x : State => unit (x (b i)) * starRingEnd ℂ (unit (x (b j)))) haar := fun i j =>
    (by unfold unit; fun_prop : Continuous _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hij : ∀ i j, ∫ x, unit (x (b i)) * starRingEnd ℂ (unit (x (b j))) ∂haar = if i = j then 1 else 0 := fun i j => by
    split_ifs with h
    · subst h; simp [unit_mul_conj]
    · exact integral_cross hb h
  have sum : ∀ x : State, collectiveOn b x = (M : ℂ)⁻¹ * ∑ i, ∑ j, unit (x (b i)) * starRingEnd ℂ (unit (x (b j))) := fun x => by
    change ((‖_‖ ^ 2 / (M : ℝ) : ℝ) : ℂ) = _
    push_cast
    rw [← Complex.mul_conj', map_sum, Finset.sum_mul_sum, div_eq_inv_mul]
  simp_rw [sum]
  rw [integral_const_mul, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint i j]
  simp_rw [integral_finsetSum _ fun j _ => hint _ j, hij]
  simp [NeZero.ne M]

theorem kT_eq_one [NeZero M] (hb : Injective b) : kT b = 1 := by simp [kT, integral_collectiveOn hb]

/-- **THEOREM** (the temperature is the whole's own average). Along the evolution, from any state, what the bath carries averages to `1`. -/
theorem bath_mean [NeZero M] (hb : Injective b) :
    TendstoUniformly (fun T x => timeAvg (fun t => collectiveOn b (x + flow t)) T) (fun _ => (1 : ℂ)) atTop := by
  simpa [integral_collectiveOn hb] using flow_uniform_haar (collectiveOn b)

/-! ## Enough for a bit -/

/-- **THEOREM** (Landauer). Clearing an even bit costs at least `kT log 2`. -/
theorem erase_bit {bath : S3.ThermalBath} (P : S3.ThermodynamicProcess Bool bath) (hi : ∀ i, P.initial.prob i = 1 / 2)
    (hf : P.final = S0.ProbDist.pointMass true) : bath.kT * Real.log 2 ≤ P.heat := by
  have h := P.second_law
  have he : S0.shannonEntropy P.initial = Real.log 2 := by simp [S0.shannonEntropy, hi, Real.log_inv]
  rw [hf, S0.shannonEntropy_pointMass, he] at h
  simpa using h

/-- **Assumed**: the energy that is enough is the bath's mean, which does no work, and `kT log 2` above it. -/
def enough (b : Fin M → Nat.Primes) : ℝ := kT b + kT b * Real.log 2

theorem enough_eq [NeZero M] (hb : Injective b) : enough b = 1 + Real.log 2 := by rw [enough, kT_eq_one hb, one_mul]

theorem enough_lt_two [NeZero M] (hb : Injective b) : enough b < 2 := by linarith [enough_eq hb, Real.log_two_lt_d9]

/-- **THEOREM.** If the bath's mean could pass too, one mode would register at every `t`. -/
theorem one_registers [NeZero M] (hb : Injective b) (q : Fin 1 → Nat.Primes) (t : ℝ) : Registers q (kT b * Real.log 2) t := by
  rw [Registers, kT_eq_one hb, collective_one, one_mul]
  linarith [Real.log_two_lt_d9]

/-- **THEOREM.** It takes at least two modes to carry enough. -/
theorem two_le [NeZero M] (hb : Injective b) {t : ℝ} (h : Registers q (enough b) t) : 2 ≤ N := by
  have : (1 : ℝ) < N := by linarith [h.trans (collective_le _), enough_eq hb, Real.log_pos one_lt_two]
  exact_mod_cast this

/-- **THEOREM** (registering visits, with the bath anywhere). Record `p`, supply `q` of two or more, bath `b`, all distinct. At arbitrarily large
`t`, at one value of it, the record is in `c`, the supply carries enough, and the bath is in any open set `V`. -/
theorem aligned_visit_bath [NeZero M] (hp : Injective p) (hq : Injective q) (hb : Injective b) (hpq : ∀ X j, p X ≠ q j)
    (hpb : ∀ X k, p X ≠ b k) (hqb : ∀ j k, q j ≠ b k) (hN : 2 ≤ N) {V : Set (Fin M → ModePhase)} (hV : IsOpen V) (hne : V.Nonempty)
    (c : Phase L) (a : ℝ) : ∃ t > a, Visits p c t ∧ Registers q (enough b) t ∧ reading b t ∈ V := by
  let U : Set (Fin (N + M) → ModePhase) :=
    {x | enough b < collective (fun j => x (Fin.castAdd M j)) ∧ (fun k => x (Fin.natAdd N k)) ∈ V}
  have hU : IsOpen U := (isOpen_lt continuous_const (continuous_collective.comp (by fun_prop))).inter (hV.preimage (by fun_prop))
  obtain ⟨v, hv⟩ := hne
  have hUne : Fin.append 0 v ∈ U := by
    refine ⟨?_, by simpa using hv⟩
    simp only [Fin.append_left]
    exact ((enough_lt_two hb).trans_le (by exact_mod_cast hN)).trans_eq (collective_zero N).symm
  obtain ⟨t, ht, hvis, hx⟩ := joint_visit hp (Fin.append_injective_iff.2 ⟨hq, hb, hqb⟩)
    (fun X => Fin.addCases (fun j => by simp [hpq]) fun k => by simp [hpb]) hU ⟨_, hUne⟩ c a
  refine ⟨t, ht, hvis, ?_, ?_⟩
  · have h := hx.1; simp only [reading, Fin.append_left] at h; exact h.le
  · have h := hx.2; simp only [reading, Fin.append_right] at h; exact h

/-- **THEOREM.** A registration at an exact alignment away from the fold has exactly two modes. -/
theorem exact_two [NeZero M] (hb : Injective b) (hq : Injective q) {t : ℝ} (ht : t ≠ 0) (hx : collective (reading q t) = N)
    (h : Registers q (enough b) t) : N = 2 := by
  have h2 := two_le hb h
  by_contra hne
  exact ht ((collective_eq_iff (by omega) hq t).1 hx)

/-- **THEOREM.** Every two modes align exactly at some `t` away from the fold, and register there. -/
theorem pair_registers [NeZero M] (hb : Injective b) {q : Fin 2 → Nat.Primes} (hq : Injective q) :
    ∃ t ≠ 0, collective (reading q t) = 2 ∧ Registers q (enough b) t := by
  have hne : ((q 0 : Nat.Primes) : ℕ) ≠ q 1 := fun e => by have := hq (Subtype.ext e); simp at this
  obtain ⟨t, ht, he⟩ := pair_aligns (q 0).2 (q 1).2 hne
  have hx : collective (reading q t) = 2 := by
    have hs : ‖signal (q 1) t‖ = 1 := by rw [signal, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I]
    simp only [collective, Fin.sum_univ_two, reading, unit_flow, he, ← two_mul, norm_mul, Complex.norm_conj, hs]
    norm_num
  exact ⟨t, ht, hx, by rw [Registers, hx]; exact (enough_lt_two hb).le⟩

end

end DimensionalUnification.Alignment

#print axioms DimensionalUnification.Alignment.collective_le
#print axioms DimensionalUnification.Alignment.collective_eq_iff
#print axioms DimensionalUnification.Alignment.joint_visit
#print axioms DimensionalUnification.Alignment.aligned_visit
#print axioms DimensionalUnification.Alignment.visitRegisters
#print axioms DimensionalUnification.Alignment.registered_shared
#print axioms DimensionalUnification.Alignment.selects
#print axioms DimensionalUnification.Alignment.never_registers
#print axioms DimensionalUnification.Alignment.edge_registers_iff
#print axioms DimensionalUnification.Alignment.integral_collectiveOn
#print axioms DimensionalUnification.Alignment.bath_mean
#print axioms DimensionalUnification.Alignment.erase_bit
#print axioms DimensionalUnification.Alignment.one_registers
#print axioms DimensionalUnification.Alignment.two_le
#print axioms DimensionalUnification.Alignment.aligned_visit_bath
#print axioms DimensionalUnification.Alignment.exact_two
#print axioms DimensionalUnification.Alignment.pair_registers
