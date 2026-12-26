import DimensionalUnification.Hangs.Bind

/-!
# Coupling to one common mode is thermodynamically favoured

`Bind` gives an interaction between two systems that never act on each other, through a mode that they share. It leaves two questions: which mode is
shared, and why anything should couple to it. The author's answer (23 December 2026): "common modes are the shared thing. Nth dimensional
correlations are thermodynamically favored". This file takes the first as its setting, and proves the second in the simplest case: one common mode,
which moves freely, so that the correlations it makes among many systems are built from pairs.

**The setting.** Any number of systems, each coupled to one common mode with a coupling strength in `K`. None of them acts on another. The weights
are Boltzmann weights at equilibrium: with the common mode at `x`, a configuration `s` of coupling strengths has the weight `∏ exp (c x s i)`, and
`x` itself has a Gaussian distribution. `c` sets the overall scale of the coupling. It is a setting, and what follows holds for every `c` but zero.
* `independent_given_mode`: **with the common mode fixed, the systems are independent.**
* `weight_eq`: **with the common mode integrated out, they are not.** A configuration has the weight `exp (c² S² / 2)`, where `S` is the total
  coupling strength. It goes by the square.
* `one_mode_favoured`: **the partition function of one group on one common mode is larger than that of the same systems in two groups on two
  modes.** So the free energy is lower, the more systems a common mode joins.
* `correlation_even`: take any group of an even number of systems, however large. The correlation of their coupling strengths is above zero. With no
  coupling it is zero, if both signs are allowed (`correlation_uncoupled`). `correlation_odd`: then for an odd number it is always zero, so the sign
  is left open.
* `saturates`: **with enough systems, all of them couple fully.** However weak the coupling is, and though each system may couple a little or not at
  all, with enough systems nearly all of the probability goes to two configurations: every one at full strength, all of one sign or all of the
  other.
* `one_mode_favoured_one_sign`, `saturates_one_sign`: the same when the coupling has one sign only. Then there is one such configuration, and not
  two.

**How this is meant.** The common mode stands for spacetime and the coupling strength for mass, as `CommonMode` reads them. Mass has one sign, so it
is the last two that bear on it. Then taking part in the common mode is favoured, the more so the more systems there are, and a weak coupling needs
more systems but does it all the same. What puts the systems there is another matter. The Boltzmann weights are put in, and by a change that can be
undone nothing locks for nothing (`Hysteresis.no_free_lock`): fresh modes have to take what is lost. This is a reading. Nothing here depends on it,
and nothing from those files is used.

**Gravity, by hand.** For `n` bodies of mass `m` within a distance `r`, `G m² / (r k T)` stands where `c²` does, so `c² n` is `G M m / (r k T)`. An
even ball of gas collapses under its own weight when that is more than `5`.

**What is known already.** All of the physics. `weight_eq` is the Hubbard-Stratonovich transformation (Hubbard 1959), this is the mean-field model
of a magnet of Curie and Weiss, inequalities for such correlations are Griffiths' (1967), and light that many atoms share does the same
(superradiance: Dicke 1954, Hepp and Lieb 1973). For a common mode with evenly spaced levels the same formula holds, with `c² = 2 g² / (w k T)` for
the frequency `w` and the coupling `g`, in units of `ħ`. That was checked in numbers and is not proved here.

**What is taken.** The Boltzmann weights. That there is one common mode, and that systems can couple to it. That the coupling strength costs nothing
in itself, and that none is above `1`: `PartlyLocked` charges for the freedom that is given up, and then to lock fully is not
favoured while the pull on each has a bound. That `c` does not get less as more systems join. In a magnet one takes it to, so that the energy is
extensive. The energy of gravity is not.

**What is not shown.** Many-body correlations that are not built from pairs. `S²` is a sum over pairs, so every correlation here comes from pairs,
through the one mode. A common mode that is a phase, as the prime modes are, would not give pairs only. Any dynamics: how systems come to couple,
and how long it lasts. That these are the weights which a mode of the whole gives. `PrimeOscillator` shows that systems can couple to one prime
mode, and that the whole's own evolution rotates it, but it has no weights in it. That such a mode is spacetime.
-/

namespace DimensionalUnification.Favoured

open MeasureTheory Filter Topology ProbabilityTheory

noncomputable section

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {K : Finset ℝ} {c : ℝ}

/-! ## The weights -/

/-- The Boltzmann weight of a configuration when the common mode is at `x`. It is a product, with one factor for each system. -/
def weightAt (c x : ℝ) (s : ι → ℝ) : ℝ := ∏ i, Real.exp (c * x * s i)

/-- The weight with the common mode integrated out. -/
def weight (c : ℝ) (s : ι → ℝ) : ℝ := ∫ x, weightAt c x s ∂gaussianReal 0 1

theorem weightAt_eq (c x : ℝ) (s : ι → ℝ) : weightAt c x s = Real.exp (c * (∑ i, s i) * x) := by
  rw [weightAt, ← Real.exp_sum, ← Finset.mul_sum]; ring_nf

theorem weightAt_integrable (c : ℝ) (s : ι → ℝ) : Integrable (fun x => weightAt c x s) (gaussianReal 0 1) := by
  simp only [weightAt_eq]; exact integrable_exp_mul_gaussianReal _

/-- **THEOREM** (independent, given the mode). With the common mode at `x`, the weight of two groups is the product of the weights of each. -/
theorem independent_given_mode (x : ℝ) (s : ι → ℝ) (t : κ → ℝ) : weightAt c x (Sum.elim s t) = weightAt c x s * weightAt c x t := by simp [weightAt, Fintype.prod_sum_type]

/-- **THEOREM** (integrating out the mode couples them). The weight goes by the square of the total coupling strength. -/
theorem weight_eq (c : ℝ) (s : ι → ℝ) : weight c s = Real.exp (c ^ 2 * (∑ i, s i) ^ 2 / 2) := by
  have := congrFun (mgf_id_gaussianReal (μ := 0) (v := 1)) (c * ∑ i, s i)
  simp only [mgf, id_eq] at this
  simp only [weight, weightAt_eq, this]
  congr 1
  simp
  ring

theorem weight_pos (c : ℝ) (s : ι → ℝ) : 0 < weight c s := by rw [weight_eq]; exact Real.exp_pos _

variable [DecidableEq ι] [DecidableEq κ]

/-- All configurations: a coupling strength in `K` for each system. -/
def configs (ι : Type*) [Fintype ι] [DecidableEq ι] (K : Finset ℝ) : Finset (ι → ℝ) := Fintype.piFinset fun _ => K

/-- The partition function. -/
def partition (ι : Type*) [Fintype ι] [DecidableEq ι] (c : ℝ) (K : Finset ℝ) : ℝ := ∑ s ∈ configs ι K, weight c s

theorem neg_mem_configs (sym : ∀ v ∈ K, -v ∈ K) {s : ι → ℝ} (hs : s ∈ configs ι K) : -s ∈ configs ι K := by
  simp only [configs, Fintype.mem_piFinset] at *; exact fun i => sym _ (hs i)

theorem sum_neg (sym : ∀ v ∈ K, -v ∈ K) (f : (ι → ℝ) → ℝ) : ∑ s ∈ configs ι K, f (-s) = ∑ s ∈ configs ι K, f s :=
  Finset.sum_nbij' (fun s => -s) (fun s => -s) (fun _ => neg_mem_configs sym) (fun _ => neg_mem_configs sym) (by simp) (by simp) (by simp)

theorem partition_sum : partition (ι ⊕ κ) c K = ∑ s ∈ configs ι K, ∑ t ∈ configs κ K, weight c (Sum.elim s t) := by
  rw [partition, ← Finset.sum_product']
  refine Finset.sum_nbij' (fun f => (f ∘ Sum.inl, f ∘ Sum.inr)) (fun p => Sum.elim p.1 p.2) ?_ ?_ ?_ ?_ ?_
  · intro f hf; simp only [configs, Fintype.mem_piFinset, Finset.mem_product, Function.comp_apply] at *; exact ⟨fun i => hf _, fun i => hf _⟩
  · intro p hp; simp only [configs, Fintype.mem_piFinset, Finset.mem_product] at *; rintro (i | i); exacts [hp.1 i, hp.2 i]
  · intro f _; exact Sum.elim_comp_inl_inr f
  · intro p _; simp
  · intro f _; simp [Sum.elim_comp_inl_inr]

/-- **THEOREM** (one group on one common mode is favoured over two groups on two). Its partition function is larger than the product of theirs. -/
theorem one_mode_favoured [Nonempty ι] [Nonempty κ] (hc : c ≠ 0) (sym : ∀ v ∈ K, -v ∈ K) (h1 : (1 : ℝ) ∈ K) :
    partition ι c K * partition κ c K < partition (ι ⊕ κ) c K := by
  have e : ∀ (s : ι → ℝ) (t : κ → ℝ), weight c (Sum.elim s t) = weight c s * weight c t * Real.exp (c ^ 2 * (∑ i, s i) * ∑ j, t j) := fun s t => by
    simp only [weight_eq, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, ← Real.exp_add]; congr 1; ring
  have n : ∀ t : κ → ℝ, weight c (-t) = weight c t := fun t => by simp [weight_eq]
  have half : partition (ι ⊕ κ) c K = ∑ s ∈ configs ι K, ∑ t ∈ configs κ K, weight c s * weight c t * Real.cosh (c ^ 2 * (∑ i, s i) * ∑ j, t j) := by
    have a : partition (ι ⊕ κ) c K = ∑ s ∈ configs ι K, ∑ t ∈ configs κ K, weight c s * weight c t * Real.exp (-(c ^ 2 * (∑ i, s i) * ∑ j, t j)) := by
      rw [partition_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [← sum_neg sym]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [e, n]; congr 2; simp
    have b := partition_sum (ι := ι) (κ := κ) (c := c) (K := K)
    simp only [e] at b
    have d : partition (ι ⊕ κ) c K = (partition (ι ⊕ κ) c K + partition (ι ⊕ κ) c K) / 2 := by ring
    rw [d]; nth_rw 1 [b]; rw [a, ← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Real.cosh_eq]; ring
  have p : ∀ s : ι → ℝ, ∀ t : κ → ℝ, 0 < weight c s * weight c t := fun s t => mul_pos (weight_pos c s) (weight_pos c t)
  have le : ∀ s : ι → ℝ, ∀ t : κ → ℝ, weight c s * weight c t ≤ weight c s * weight c t * Real.cosh (c ^ 2 * (∑ i, s i) * ∑ j, t j) := fun s t =>
    le_mul_of_one_le_right (p s t).le (Real.one_le_cosh _)
  rw [half, partition, partition, Finset.sum_mul_sum]
  refine Finset.sum_lt_sum (fun s _ => Finset.sum_le_sum fun t _ => le s t) ⟨fun _ => 1, by simp [configs, h1], ?_⟩
  refine Finset.sum_lt_sum (fun t _ => le _ t) ⟨fun _ => 1, by simp [configs, h1], ?_⟩
  refine lt_mul_of_one_lt_right (p _ _) (Real.one_lt_cosh.2 ?_)
  have : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have : (Fintype.card κ : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  positivity

/-- **THEOREM** (the same, for coupling of one sign). If no coupling strength is below zero, as with mass, one group is favoured over two all the
same. -/
theorem one_mode_favoured_one_sign [Nonempty ι] [Nonempty κ] (hc : c ≠ 0) (h0 : ∀ v ∈ K, 0 ≤ v) (h1 : (1 : ℝ) ∈ K) :
    partition ι c K * partition κ c K < partition (ι ⊕ κ) c K := by
  have e : ∀ (s : ι → ℝ) (t : κ → ℝ), weight c (Sum.elim s t) = weight c s * weight c t * Real.exp (c ^ 2 * ((∑ i, s i) * ∑ j, t j)) := fun s t => by
    simp only [weight_eq, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, ← Real.exp_add]; congr 1; ring
  have p : ∀ s : ι → ℝ, ∀ t : κ → ℝ, 0 < weight c s * weight c t := fun s t => mul_pos (weight_pos c s) (weight_pos c t)
  have le : ∀ s ∈ configs ι K, ∀ t ∈ configs κ K, weight c s * weight c t ≤ weight c (Sum.elim s t) := fun s hs t ht => by
    simp only [configs, Fintype.mem_piFinset] at hs ht
    rw [e]
    exact le_mul_of_one_le_right (p s t).le (Real.one_le_exp (mul_nonneg (sq_nonneg c)
      (mul_nonneg (Finset.sum_nonneg fun i _ => h0 _ (hs i)) (Finset.sum_nonneg fun j _ => h0 _ (ht j)))))
  have o : (fun _ => 1 : ι → ℝ) ∈ configs ι K := by simp [configs, h1]
  have o' : (fun _ => 1 : κ → ℝ) ∈ configs κ K := by simp [configs, h1]
  rw [partition_sum, partition, partition, Finset.sum_mul_sum]
  refine Finset.sum_lt_sum (fun s hs => Finset.sum_le_sum fun t ht => le s hs t ht) ⟨_, o, ?_⟩
  refine Finset.sum_lt_sum (fun t ht => le _ o t ht) ⟨_, o', ?_⟩
  rw [e]
  refine lt_mul_of_one_lt_right (p _ _) (Real.one_lt_exp_iff.2 ?_)
  have : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have : (0 : ℝ) < Fintype.card κ := by exact_mod_cast Fintype.card_pos
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  positivity

/-! ## Correlations of every order -/

/-- The correlation of the coupling strengths in the group `A`, not divided by the partition function. -/
def correlation (c : ℝ) (K : Finset ℝ) (A : Finset ι) : ℝ := ∑ s ∈ configs ι K, (∏ i ∈ A, s i) * weight c s

/-- **THEOREM** (the sign is open). If both signs are allowed, a group of an odd number has no correlation. -/
theorem correlation_odd (sym : ∀ v ∈ K, -v ∈ K) {A : Finset ι} (hA : Odd A.card) : correlation c K A = 0 := by
  have h : correlation c K A = -correlation c K A := by
    nth_rw 1 [correlation]
    rw [← sum_neg sym, correlation, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [Pi.neg_apply, Finset.prod_neg, hA.neg_one_pow, weight_eq, Finset.sum_neg_distrib, neg_sq]; ring
  linarith

/-- **THEOREM** (every even correlation is there). For any group of an even number of systems, of any size, the correlation is above zero. -/
theorem correlation_even (hc : c ≠ 0) (h1 : (1 : ℝ) ∈ K) {A : Finset ι} (hA : Even A.card) : 0 < correlation c K A := by
  let M : ℝ → ℝ := fun x => ∑ v ∈ K, v * Real.exp (c * x * v)
  let L : ℝ → ℝ := fun x => ∑ v ∈ K, Real.exp (c * x * v)
  have f : ∀ x, ∑ s ∈ configs ι K, (∏ i ∈ A, s i) * weightAt c x s = M x ^ A.card * L x ^ Aᶜ.card := fun x => by
    have a : ∏ i, (∑ v ∈ K, (if i ∈ A then v else 1) * Real.exp (c * x * v)) = M x ^ A.card * L x ^ Aᶜ.card := by
      rw [← Finset.prod_mul_prod_compl A]
      congr 1
      · rw [← Finset.prod_const]; exact Finset.prod_congr rfl fun i hi => by simp [M, hi]
      · rw [← Finset.prod_const]; exact Finset.prod_congr rfl fun i hi => by simp [L, Finset.mem_compl.1 hi]
    rw [← a, Finset.prod_univ_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.prod_mul_distrib, weightAt]
    simp [Finset.prod_ite_mem]
  have g : correlation c K A = ∫ x, M x ^ A.card * L x ^ Aᶜ.card ∂gaussianReal 0 1 := by
    simp only [← f]
    rw [integral_finsetSum _ fun s _ => (weightAt_integrable c s).const_mul _]
    simp only [correlation, weight, integral_const_mul]
  have int : Integrable (fun x => M x ^ A.card * L x ^ Aᶜ.card) (gaussianReal 0 1) := by
    simp only [← f]; exact integrable_finsetSum _ fun s _ => (weightAt_integrable c s).const_mul _
  have Lpos : ∀ x, 0 < L x := fun x => Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨1, h1⟩
  have cont : Continuous fun x => M x ^ A.card * L x ^ Aᶜ.card := by fun_prop
  rw [g, integral_pos_iff_support_of_nonneg (fun x => mul_nonneg (hA.pow_nonneg _) (pow_nonneg (Lpos x).le _)) int]
  have somewhere : ∃ x, M x ≠ 0 := by
    by_cases z : ∑ v ∈ K, v = 0
    · refine ⟨1 / c, ne_of_gt ?_⟩
      rw [← z]
      have up : ∀ v : ℝ, v ≤ v * Real.exp v := fun v => by
        rcases le_total 0 v with h | h
        · exact le_mul_of_one_le_right h (Real.one_le_exp h)
        · nlinarith [Real.exp_le_one_iff.2 h]
      have r : M (1 / c) = ∑ v ∈ K, v * Real.exp v := Finset.sum_congr rfl fun v _ => by rw [mul_one_div_cancel hc, one_mul]
      rw [r]
      exact Finset.sum_lt_sum (fun v _ => up v) ⟨1, h1, by rw [one_mul]; exact Real.one_lt_exp_iff.2 one_pos⟩
    · exact ⟨0, by simpa [M] using z⟩
  obtain ⟨x, hx⟩ := somewhere
  have pos : 0 < volume (Function.support fun x => M x ^ A.card * L x ^ Aᶜ.card) :=
    cont.isOpen_support.measure_pos volume ⟨x, mul_ne_zero (pow_ne_zero _ hx) (pow_ne_zero _ (Lpos x).ne')⟩
  exact pos_iff_ne_zero.2 fun h => pos.ne' (gaussianReal_absolutelyContinuous' 0 one_ne_zero h)

/-- **THEOREM** (no coupling, no correlation). With no coupling, and both signs allowed, every correlation is zero. -/
theorem correlation_uncoupled (sym : ∀ v ∈ K, -v ∈ K) {A : Finset ι} (hA : A.Nonempty) : correlation 0 K A = 0 := by
  obtain ⟨j, hj⟩ := hA
  have z : ∑ v ∈ K, v = 0 := by
    have : ∑ v ∈ K, v = ∑ v ∈ K, -v := Finset.sum_nbij' (fun v => -v) (fun v => -v) sym sym (by simp) (by simp) (by simp)
    rw [Finset.sum_neg_distrib] at this; linarith
  have a := Finset.prod_univ_sum (fun _ : ι => K) fun i v => if i ∈ A then v else 1
  have b : ∏ i : ι, ∑ v ∈ K, (if i ∈ A then v else 1) = 0 := Finset.prod_eq_zero (Finset.mem_univ j) (by simpa [hj] using z)
  refine Eq.trans ?_ b
  rw [correlation, a, configs]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp [weight_eq, Finset.prod_ite_mem]

/-! ## Many systems -/

/-- The weight of configurations in which `n` systems need not couple fully, relative to all at `u = 1` or all at `u = -1`. -/
def slack (c : ℝ) (K : Finset ℝ) (n : ℕ) (u : ℝ) : ℝ := (∑ v ∈ K, Real.exp (-(c ^ 2 * n / 2) * (1 - u * v))) ^ n

theorem partition_le (hK : ∀ v ∈ K, |v| ≤ 1) (n : ℕ) : partition (Fin n) c K ≤ Real.exp (c ^ 2 * n ^ 2 / 2) * (slack c K n 1 + slack c K n (-1)) := by
  have key : ∀ s ∈ configs (Fin n) K, weight c s ≤ Real.exp (c ^ 2 * n ^ 2 / 2) *
      ((∏ i, Real.exp (-(c ^ 2 * n / 2) * (1 - 1 * s i))) + ∏ i, Real.exp (-(c ^ 2 * n / 2) * (1 - (-1) * s i))) := fun s hs => by
    simp only [configs, Fintype.mem_piFinset] at hs
    have b : |∑ i, s i| ≤ n := (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => hK _ (hs i)).trans (by simp))
    have q : ∀ u : ℝ, ∏ i, Real.exp (-(c ^ 2 * n / 2) * (1 - u * s i)) = Real.exp (-(c ^ 2 * n / 2) * (n - u * ∑ i, s i)) := fun u => by
      rw [← Real.exp_sum, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum]; simp
    rw [q, q, weight_eq, mul_add, ← Real.exp_add, ← Real.exp_add]
    obtain ⟨b1, b2⟩ := abs_le.1 b
    rcases le_total 0 (∑ i, s i) with h | h
    · refine le_add_of_le_of_nonneg (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le
      nlinarith [mul_nonneg (sq_nonneg c) (mul_nonneg h (sub_nonneg.2 b2))]
    · refine le_add_of_nonneg_of_le (Real.exp_pos _).le (Real.exp_le_exp.2 ?_)
      nlinarith [mul_nonneg (sq_nonneg c) (mul_nonneg (neg_nonneg.2 h) (sub_nonneg.2 (neg_le.1 b1)))]
  have r : ∀ u, ∑ s ∈ configs (Fin n) K, ∏ i, Real.exp (-(c ^ 2 * n / 2) * (1 - u * s i)) = slack c K n u := fun u => by
    have := Finset.prod_univ_sum (fun _ : Fin n => K) fun _ v => Real.exp (-(c ^ 2 * n / 2) * (1 - u * v))
    rw [slack, configs, ← this]; simp
  refine (Finset.sum_le_sum key).trans_eq ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib, r, r]

theorem slack_tendsto (hc : c ≠ 0) {u : ℝ} (hu : u = 1 ∨ u = -1) (hK : ∀ v ∈ K, |v| ≤ 1) (h1 : u ∈ K) : Tendsto (fun n : ℕ => slack c K n u) atTop (𝓝 1) := by
  have uu : u * u = 1 := by rcases hu with rfl | rfl <;> norm_num
  let r : ℕ → ℝ := fun n => ∑ v ∈ K.erase u, Real.exp (-(c ^ 2 * n / 2) * (1 - u * v))
  have e : ∀ n, slack c K n u = (1 + r n) ^ n := fun n => by
    rw [slack, ← Finset.add_sum_erase _ _ h1, uu]; simp [r]
  have r0 : ∀ n, 0 ≤ r n := fun n => Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le
  have z : Tendsto (fun n : ℕ => n * r n) atTop (𝓝 0) := by
    simp only [r, Finset.mul_sum]
    rw [show (0 : ℝ) = ∑ v ∈ K.erase u, 0 by simp]
    refine tendsto_finsetSum _ fun v hv => ?_
    obtain ⟨hv, hvK⟩ := Finset.mem_erase.1 hv
    have gap : 0 < 1 - u * v := by
      have := abs_le.1 (hK v hvK)
      rcases hu with rfl | rfl
      · have := lt_of_le_of_ne this.2 hv; linarith
      · have := lt_of_le_of_ne this.1 (Ne.symm hv); linarith
    have a : 0 < c ^ 2 / 2 * (1 - u * v) := by positivity
    have t := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp (tendsto_natCast_atTop_atTop.const_mul_atTop a)
    have t' := t.const_mul (c ^ 2 / 2 * (1 - u * v))⁻¹
    rw [mul_zero] at t'
    refine t'.congr fun n => ?_
    simp only [Function.comp_apply, pow_one]
    rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ a.ne', one_mul]
    congr 2; ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by simpa using (Real.continuous_exp.tendsto 0).comp z) (fun n => ?_) fun n => ?_
  · rw [e]; exact one_le_pow₀ (by linarith [r0 n])
  · rw [e]; simp only [Function.comp_apply]
    calc (1 + r n) ^ n ≤ Real.exp (r n) ^ n := by gcongr; linarith [Real.add_one_le_exp (r n)]
      _ = Real.exp (n * r n) := by rw [← Real.exp_nat_mul]

/-- The probability of the two configurations in which all `n` systems couple at full strength, with the same sign. -/
def saturated (c : ℝ) (K : Finset ℝ) (n : ℕ) : ℝ := (weight c (fun _ : Fin n => (1 : ℝ)) + weight c (fun _ : Fin n => (-1 : ℝ))) / partition (Fin n) c K

/-- **THEOREM** (with enough systems, all couple fully). However weak the coupling is, and though a system may couple a little or not at all: with
enough systems, nearly all of the probability goes to the two configurations in which every one is at full strength, all of the same sign. -/
theorem saturates (hc : c ≠ 0) (hK : ∀ v ∈ K, |v| ≤ 1) (h1 : (1 : ℝ) ∈ K) (h2 : (-1 : ℝ) ∈ K) : Tendsto (saturated c K) atTop (𝓝 1) := by
  have E : ∀ n : ℕ, weight c (fun _ : Fin n => (1 : ℝ)) + weight c (fun _ : Fin n => (-1 : ℝ)) = Real.exp (c ^ 2 * n ^ 2 / 2) * 2 := fun n => by simp [weight_eq]; ring
  have T : ∀ n, 0 < partition (Fin n) c K := fun n => Finset.sum_pos (fun s _ => weight_pos c s) ⟨fun _ => 1, by simp [configs, h1]⟩
  have low : Tendsto (fun n : ℕ => 2 / (slack c K n 1 + slack c K n (-1))) atTop (𝓝 1) := by
    have := (tendsto_const_nhds (x := (2 : ℝ))).div ((slack_tendsto hc (.inl rfl) hK h1).add (slack_tendsto hc (.inr rfl) hK h2)) (by norm_num)
    rw [show (2 : ℝ) / (1 + 1) = 1 by norm_num] at this
    exact this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' low tendsto_const_nhds (.of_forall fun n => ?_) ?_
  · have s0 : 0 < slack c K n 1 + slack c K n (-1) := by
      exact (mul_pos_iff_of_pos_left (Real.exp_pos _)).1 ((T n).trans_le (partition_le hK n))
    rw [saturated, E, div_le_div_iff₀ s0 (T n)]
    nlinarith [partition_le (c := c) hK n]
  · filter_upwards [eventually_ge_atTop 1] with n hn
    rw [saturated, div_le_one (T n)]
    have ne : (fun _ : Fin n => (1 : ℝ)) ≠ fun _ => -1 := fun h => by have := congrFun h ⟨0, hn⟩; norm_num at this
    rw [← Finset.sum_pair ne]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun s hs => ?_) fun s _ _ => (weight_pos c s).le
    rcases Finset.mem_insert.1 hs with rfl | hs
    · simp [configs, h1]
    · rw [Finset.mem_singleton.1 hs]; simp [configs, h2]

/-- **THEOREM** (the same, for coupling of one sign). If no coupling strength is below zero, as with mass, then with enough systems nearly all of
the probability goes to the one configuration in which every system is at full strength. -/
theorem saturates_one_sign (hc : c ≠ 0) (h0 : ∀ v ∈ K, 0 ≤ v) (hK : ∀ v ∈ K, v ≤ 1) (h1 : (1 : ℝ) ∈ K) :
    Tendsto (fun n : ℕ => weight c (fun _ : Fin n => (1 : ℝ)) / partition (Fin n) c K) atTop (𝓝 1) := by
  have T : ∀ n, 0 < partition (Fin n) c K := fun n => Finset.sum_pos (fun s _ => weight_pos c s) ⟨fun _ => 1, by simp [configs, h1]⟩
  have E : ∀ n : ℕ, weight c (fun _ : Fin n => (1 : ℝ)) = Real.exp (c ^ 2 * n ^ 2 / 2) := fun n => by simp [weight_eq]
  have le : ∀ n : ℕ, partition (Fin n) c K ≤ Real.exp (c ^ 2 * n ^ 2 / 2) * slack c K n 1 := fun n => by
    have r := Finset.prod_univ_sum (fun _ : Fin n => K) fun _ v => Real.exp (-(c ^ 2 * n / 2) * (1 - 1 * v))
    have r' : slack c K n 1 = ∑ s ∈ configs (Fin n) K, ∏ i, Real.exp (-(c ^ 2 * n / 2) * (1 - 1 * s i)) := by rw [slack, configs, ← r]; simp
    rw [r', Finset.mul_sum]
    refine Finset.sum_le_sum fun s hs => ?_
    simp only [configs, Fintype.mem_piFinset] at hs
    have b1 : 0 ≤ ∑ i, s i := Finset.sum_nonneg fun i _ => h0 _ (hs i)
    have b2 : ∑ i, s i ≤ n := (Finset.sum_le_sum fun i _ => hK _ (hs i)).trans (by simp)
    rw [← Real.exp_sum, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, weight_eq, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, one_mul]
    nlinarith [mul_nonneg (sq_nonneg c) (mul_nonneg b1 (sub_nonneg.2 b2))]
  have s0 : ∀ n, 0 < slack c K n 1 := fun n => (mul_pos_iff_of_pos_left (Real.exp_pos _)).1 ((T n).trans_le (le n))
  have low : Tendsto (fun n : ℕ => 1 / slack c K n 1) atTop (𝓝 1) := by
    have := (tendsto_const_nhds (x := (1 : ℝ))).div (slack_tendsto hc (.inl rfl) (fun v hv => abs_le.2 ⟨by linarith [h0 v hv], hK v hv⟩) h1) one_ne_zero
    rw [div_one] at this
    exact this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le low tendsto_const_nhds (fun n => ?_) fun n => ?_
  · simp only [E]
    rw [div_le_div_iff₀ (s0 n) (T n), one_mul]; exact le n
  · simp only
    rw [div_le_one (T n)]
    exact Finset.single_le_sum (f := fun s => weight c s) (fun s _ => (weight_pos c s).le) (by simp [configs, h1])

end

end DimensionalUnification.Favoured

#print axioms DimensionalUnification.Favoured.weight_eq
#print axioms DimensionalUnification.Favoured.one_mode_favoured
#print axioms DimensionalUnification.Favoured.one_mode_favoured_one_sign
#print axioms DimensionalUnification.Favoured.correlation_odd
#print axioms DimensionalUnification.Favoured.correlation_even
#print axioms DimensionalUnification.Favoured.correlation_uncoupled
#print axioms DimensionalUnification.Favoured.saturates
#print axioms DimensionalUnification.Favoured.saturates_one_sign
