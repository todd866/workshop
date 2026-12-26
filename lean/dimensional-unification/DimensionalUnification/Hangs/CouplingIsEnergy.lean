import DimensionalUnification.Hangs.PrimeOscillator

/-!
# Coupling strength is energy

In `Bind` two systems coupled to one shared mode get a joint phase by the product of their coupling strengths. The strengths were put in. Here they
are settled, up to one constant that is the same for everything.

**How strong the coupling is.** A system here is a level `m` of the whole, made of modes other than the shared one. Its energy is `log m`. Two
systems together are the level `a b`, and their energies add.
* `coupling_is_energy`: **let the coupling strength of systems together be the sum of theirs, and let it never fall as the energy grows. Then it is
  one constant times the energy.** The constant is the same whatever the system is made of.

**The coupling, in the whole.**
* `coupling`: a change of waves that displaces the shared mode `p` by an amount that depends on the system beside it (`coupling_beside`): a
  controlled displacement. In the forward whole it keeps lengths (`coupling_norm`), and it makes no negative energy (`coupling_forward`). The system
  and the shared mode are both parts of the one whole.
* `evolution_phase`: **let the whole's own evolution run, with the coupling on at every quarter period of the mode, for one period. What the
  coupling adds is a geometric phase by the square of the coupling strength** (`phase`), so by the square of the energy. The mode is as the
  evolution alone would have left it.
* `joint_phase`: so two systems together have a phase that neither has alone, by the product of their energies.
* `joint_phase_of_additive`: the same for any coupling strength that adds and never falls with energy.

**How this is meant.** Read the shared mode as the common mode, and coupling strength as mass. Then mass is energy, with one constant for
everything, which is the form of the equivalence principle, and the interaction of two systems goes by the product of their masses. This is a
reading. Nothing here depends on it.

**What is known already.** That a rule which adds over products and never falls is a multiple of the logarithm is Erdős's theorem (1946), here in
its easy case. Controlled displacements are common in the physics of trapped ions.

**What is taken.** That systems couple to the mode at all. That coupling strengths add, and never fall with energy. That the coupling acts at those
four times, which also settles the sign. **Not shown.** What the constant is. The same for many shared modes at once. Any distance, so there is no
force here. That this is gravity.
-/

namespace DimensionalUnification.CouplingIsEnergy

open MeasureTheory Function Filter
open DimensionalUnification.Whole DimensionalUnification.Levels DimensionalUnification.Bind DimensionalUnification.PrimeOscillator
open DimensionalUnification.WholeMaking (Amp)
open DimensionalUnification.CommonMode (along)
open DimensionalUnification.NonnegativeEnergy (lev coef coef_lev phaseShift forward)
open DimensionalUnification.LineShift (phaseShift_lev)
open scoped ComplexConjugate InnerProductSpace Topology

noncomputable section

/-! ## How strong the coupling is -/

/-- **THEOREM (coupling strength is energy).** Let `f m` be the coupling strength of the level `m`. If it adds when systems are put together, and
never falls as the energy grows, it is one constant times the energy. -/
theorem coupling_is_energy {f : ℕ → ℝ} (adds : ∀ m n, m ≠ 0 → n ≠ 0 → f (m * n) = f m + f n) (grows : ∀ m n, m ≠ 0 → m ≤ n → f m ≤ f n) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ n, n ≠ 0 → f n = c * Real.log n := by
  have f1 : f 1 = 0 := by
    have h := adds 1 1 one_ne_zero one_ne_zero
    rw [mul_one] at h
    linarith
  have fpow : ∀ n, n ≠ 0 → ∀ k : ℕ, f (n ^ k) = k * f n := fun n hn k => by
    induction k with
    | zero => rw [pow_zero, f1, Nat.cast_zero, zero_mul]
    | succ k ih =>
      rw [pow_succ, adds _ _ (pow_ne_zero k hn) hn, ih]
      push_cast
      ring
  have h2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have f2 : 0 ≤ f 2 := f1 ▸ grows 1 2 one_ne_zero one_le_two
  refine ⟨f 2 / Real.log 2, div_nonneg f2 h2.le, fun n hn => ?_⟩
  have key : ∀ N : ℕ, N * |f n * Real.log 2 - f 2 * Real.log n| ≤ f 2 * Real.log 2 := fun N => by
    have hN : n ^ N ≠ 0 := pow_ne_zero N hn
    set k := Nat.log 2 (n ^ N) with hk
    have a1 : 2 ^ k ≤ n ^ N := Nat.pow_log_le_self 2 hN
    have a2 : n ^ N ≤ 2 ^ (k + 1) := (Nat.lt_pow_succ_log_self one_lt_two (n ^ N)).le
    have b1 := grows _ _ (pow_ne_zero k two_ne_zero) a1
    have b2 := grows _ _ hN a2
    rw [fpow 2 two_ne_zero, fpow n hn] at b1 b2
    have hpos : (0 : ℝ) < (n : ℝ) ^ N := by exact_mod_cast Nat.pos_of_ne_zero hN
    have c1 : (k : ℝ) * Real.log 2 ≤ N * Real.log n := by
      rw [← Real.log_pow, ← Real.log_pow]
      exact Real.log_le_log (by positivity) (by exact_mod_cast a1)
    have c2 : (N : ℝ) * Real.log n ≤ (k + 1 : ℕ) * Real.log 2 := by
      rw [← Real.log_pow, ← Real.log_pow]
      exact Real.log_le_log hpos (by exact_mod_cast a2)
    push_cast at b2 c2
    rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) N), ← abs_mul, abs_le]
    constructor
    · have := mul_le_mul_of_nonneg_right b1 h2.le
      have := mul_le_mul_of_nonneg_left c2 f2
      linarith
    · have := mul_le_mul_of_nonneg_right b2 h2.le
      have := mul_le_mul_of_nonneg_left c1 f2
      linarith
  have hz : |f n * Real.log 2 - f 2 * Real.log n| = 0 := by
    by_contra hne
    have hp : 0 < |f n * Real.log 2 - f 2 * Real.log n| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hne)
    obtain ⟨N, hN⟩ := exists_nat_gt (f 2 * Real.log 2 / |f n * Real.log 2 - f 2 * Real.log n|)
    rw [div_lt_iff₀ hp] at hN
    exact absurd (key N) (not_le.2 hN)
  have h3 := sub_eq_zero.1 (abs_eq_zero.1 hz)
  field_simp
  linarith

/-! ## A system beside the shared mode -/

variable (p : Nat.Primes)

/-- A system made of modes other than `p`. -/
abbrev System := {m : ℕ // m ≠ 0 ∧ ¬(p : ℕ) ∣ m}

variable {p}

theorem together_ne_zero (m : System p) (k : ℕ) : (p : ℕ) ^ k * m.1 ≠ 0 := mul_ne_zero (pow_ne_zero k p.2.ne_zero) m.2.1

/-- The quanta in the mode and the system beside it can be read off the level. -/
theorem read_off {m n : System p} {j k : ℕ} (h : (p : ℕ) ^ j * m.1 = (p : ℕ) ^ k * n.1) : j = k ∧ m = n := by
  have no : ∀ {m n : System p} {j k : ℕ}, (p : ℕ) ^ j * m.1 = (p : ℕ) ^ k * n.1 → ¬j < k := fun {m n j k} h hjk => by
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_lt hjk
    refine m.2.2 ⟨(p : ℕ) ^ i * n.1, ?_⟩
    refine Nat.eq_of_mul_eq_mul_left (pow_pos p.2.pos j) (h.trans ?_)
    ring
  have hjk : j = k := le_antisymm (not_lt.1 (no h.symm)) (not_lt.1 (no h))
  subst hjk
  exact ⟨rfl, Subtype.ext (Nat.eq_of_mul_eq_mul_left (pow_pos p.2.pos j) h)⟩

theorem lev_inner {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) : ⟪(lev m : Amp), lev n⟫_ℂ = if m = n then 1 else 0 := coef_lev hm hn

theorem beside_levels (m : System p) : Orthonormal ℂ fun k : ℕ => (lev ((p : ℕ) ^ k * m.1) : Amp) := by
  classical
  rw [orthonormal_iff_ite]
  intro j k
  rw [lev_inner (together_ne_zero m j) (together_ne_zero m k)]
  by_cases h : j = k
  · rw [ite_eq_left h, ite_eq_left (by rw [h])]
  · rw [ite_eq_right h, ite_eq_right fun h' => h (read_off h').1]

/-- **The shared mode with the system `m` beside it.** -/
def beside (m : System p) : Mode →ₗᵢ[ℂ] Amp := (beside_levels m).orthogonalFamily.linearIsometry

theorem beside_number (m : System p) (k : ℕ) : beside m (number k) = lev ((p : ℕ) ^ k * m.1) := by
  show (beside_levels m).orthogonalFamily.linearIsometry (lp.single 2 k 1) = _
  rw [OrthogonalFamily.linearIsometry_apply_single]
  exact one_smul ℂ _

theorem hasSum_beside (m : System p) (x : Mode) : HasSum (fun k => x k • (lev ((p : ℕ) ^ k * m.1) : Amp)) (beside m x) := by
  refine ((hasSum_number x).mapL (beside m).toContinuousLinearMap).congr_fun fun k => ?_
  show x k • (lev ((p : ℕ) ^ k * m.1) : Amp) = beside m (x k • number k)
  rw [map_smul, beside_number]

theorem beside_forward (m : System p) (x : Mode) : beside m x ∈ forward :=
  (Submodule.isClosed_topologicalClosure _).mem_of_tendsto (hasSum_beside m x) (.of_forall fun _ => Submodule.sum_mem _ fun k _ =>
    Submodule.smul_mem _ _ (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨_, together_ne_zero m k, rfl⟩)))

theorem beside_apart {m n : System p} (h : m ≠ n) (x y : Mode) : ⟪beside m x, beside n y⟫_ℂ = 0 := by
  have h1 : ∀ j, ⟪(lev ((p : ℕ) ^ j * m.1) : Amp), beside n y⟫_ℂ = 0 := fun j => by
    have h2 := (hasSum_beside n y).mapL (innerSL ℂ (lev ((p : ℕ) ^ j * m.1) : Amp))
    refine h2.unique (hasSum_zero.congr_fun fun k => ?_)
    show ⟪(lev ((p : ℕ) ^ j * m.1) : Amp), y k • lev ((p : ℕ) ^ k * n.1)⟫_ℂ = 0
    rw [inner_smul_right, lev_inner (together_ne_zero m j) (together_ne_zero n k), ite_eq_right fun h' => h (read_off h').2, mul_zero]
  have h3 := (hasSum_beside m x).mapL (innerSL ℂ (beside n y))
  have h4 : ⟪beside n y, beside m x⟫_ℂ = 0 := h3.unique (hasSum_zero.congr_fun fun j => by
    show ⟪beside n y, x j • (lev ((p : ℕ) ^ j * m.1) : Amp)⟫_ℂ = 0
    rw [inner_smul_right, ← inner_conj_symm, h1, map_zero, mul_zero])
  rw [← inner_conj_symm, h4, map_zero]

/-! ## The coupling -/

theorem beside_family : OrthogonalFamily ℂ (fun _ : System p => Mode) (beside (p := p)) := fun _ _ h x y => beside_apart h x y

theorem displaced_family (g : System p → ℂ) : OrthogonalFamily ℂ (fun _ : System p => Mode) fun m => (beside m).comp (displace (g m)) :=
  fun _ _ h _ _ => beside_apart h _ _

/-- **The coupling**: the shared mode is displaced by `g m` where the system beside it is `m`. -/
def coupling (g : System p → ℂ) : Amp →L[ℂ] Amp :=
  (displaced_family g).linearIsometry.toContinuousLinearMap.comp
    (ContinuousLinearMap.adjoint (beside_family (p := p)).linearIsometry.toContinuousLinearMap)

theorem coupling_split (g : System p → ℂ) (y : lp (fun _ : System p => Mode) 2) :
    coupling g ((beside_family (p := p)).linearIsometry y) = (displaced_family g).linearIsometry y := by
  have h : ContinuousLinearMap.adjoint (beside_family (p := p)).linearIsometry.toContinuousLinearMap
      ((beside_family (p := p)).linearIsometry y) = y :=
    ext_inner_right ℂ fun z => by
      rw [ContinuousLinearMap.adjoint_inner_left]
      exact (beside_family (p := p)).linearIsometry.inner_map_map y z
  exact congrArg (displaced_family g).linearIsometry h

theorem coupling_beside (g : System p → ℂ) (m : System p) (x : Mode) : coupling g (beside m x) = beside m (displace (g m) x) := by
  classical
  have h := coupling_split g (lp.single 2 m x)
  rw [OrthogonalFamily.linearIsometry_apply_single, OrthogonalFamily.linearIsometry_apply_single] at h
  exact h

/-- Every wave of the forward whole is made of the shared mode with systems beside it. -/
theorem forward_split {F : Amp} (hF : F ∈ forward) : ∃ y, (beside_family (p := p)).linearIsometry y = F := by
  have hle : forward ≤ LinearMap.range (beside_family (p := p)).linearIsometry.toLinearMap := by
    rw [OrthogonalFamily.range_linearIsometry]
    refine Submodule.topologicalClosure_mono (Submodule.span_le.2 ?_)
    rintro _ ⟨n, hn, rfl⟩
    obtain ⟨k, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn (p : ℕ) p.2.ne_one
    have hm0 : m ≠ 0 := right_ne_zero_of_mul hn
    exact Submodule.mem_iSup_of_mem (⟨m, hm0, hm⟩ : System p) ⟨number k, beside_number ⟨m, hm0, hm⟩ k⟩
  exact hle hF

/-- **It keeps lengths** in the forward whole. -/
theorem coupling_norm (g : System p → ℂ) {F : Amp} (hF : F ∈ forward) : ‖coupling g F‖ = ‖F‖ := by
  obtain ⟨y, rfl⟩ := forward_split (p := p) hF
  rw [coupling_split, LinearIsometry.norm_map, LinearIsometry.norm_map]

/-- **It makes no negative energy.** -/
theorem coupling_forward (g : System p → ℂ) {F : Amp} (hF : F ∈ forward) : coupling g F ∈ forward := by
  obtain ⟨y, rfl⟩ := forward_split (p := p) hF
  rw [coupling_split]
  exact (Submodule.isClosed_topologicalClosure _).mem_of_tendsto ((displaced_family g).hasSum_linearIsometry y)
    (.of_forall fun s => Submodule.sum_mem _ fun m _ => beside_forward m _)

/-! ## The geometric phase -/

/-- Evolution gives the system the phase of its own energy, and rotates the mode. -/
theorem evolution_beside (m : System p) (t : ℝ) (x : Mode) :
    along t (beside m x) = level m.1 (flow t) • beside m (rotate (t * Real.log (p : ℕ)) x) := by
  have h1 := (hasSum_beside m x).mapL (along t).toContinuousLinearMap
  have h2 := (((hasSum_number x).mapL (rotate (t * Real.log (p : ℕ))).toContinuousLinearMap).mapL (beside m).toContinuousLinearMap).const_smul
    (level m.1 (flow t))
  refine h1.unique (h2.congr_fun fun k => ?_)
  show along t (x k • lev ((p : ℕ) ^ k * m.1)) = level m.1 (flow t) • beside m (rotate (t * Real.log (p : ℕ)) (x k • number k))
  have h3 : along t (lev ((p : ℕ) ^ k * m.1)) = level ((p : ℕ) ^ k * m.1) (flow t) • lev ((p : ℕ) ^ k * m.1) := phaseShift_lev (flow t) _
  have h4 : level ((p : ℕ) ^ k) (flow t) = Complex.exp ((k * (t * Real.log (p : ℕ)) : ℝ) * Complex.I) := by
    rw [level_flow (pow_ne_zero k p.2.ne_zero)]
    congr 1
    push_cast
    rw [Real.log_pow]
    push_cast
    ring
  rw [map_smul, map_smul, map_smul, rotate_number, map_smul, beside_number, h3, level_mul (pow_ne_zero k p.2.ne_zero) m.2.1, h4,
    smul_smul, smul_smul, smul_smul]
  congr 1
  ring

/-- Steps that give the system a phase and change the mode. -/
theorem iterate_beside {S : Amp → Amp} {A : Mode → Mode} {c : ℂ} (m : System p) (hS : ∀ (a : ℂ) y, S (a • y) = a • S y)
    (h : ∀ x, S (beside m x) = c • beside m (A x)) (n : ℕ) (x : Mode) : S^[n] (beside m x) = c ^ n • beside m (A^[n] x) := by
  induction n with
  | zero => rw [pow_zero, one_smul]; rfl
  | succ n ih => rw [iterate_succ_apply', ih, hS, h, smul_smul, iterate_succ_apply', pow_succ]

/-- The geometric phase for the coupling strength `f`, where the system is `m`. -/
def phase (f : ℕ → ℝ) (d : ℂ) (m : ℕ) : ℝ := f m ^ 2 * -(2 * ‖d‖ ^ 2)

/-- **THEOREM (what coupling adds to evolution).** Let evolution run for one period of the mode, with the coupling `f m` on at every quarter. The
state is as evolution alone would have made it, with a geometric phase by the square of `f m`. -/
theorem evolution_phase (f : ℕ → ℝ) (d : ℂ) (m : System p) (x : Mode) :
    (fun y => coupling (fun n : System p => (f n.1 : ℂ) * d) (along (quarter p) y))^[4] (beside m x) =
      Complex.exp ((phase f d m.1 : ℝ) * Complex.I) • (along (quarter p))^[4] (beside m x) := by
  have hm : ∀ y, along (quarter p) (beside m y) = level m.1 (flow (quarter p)) • beside m (rotate (Real.pi / 2) y) := fun y => by
    rw [evolution_beside, quarter_mul]
  have h1 := iterate_beside (S := fun y => coupling (fun n : System p => (f n.1 : ℂ) * d) (along (quarter p) y))
    (A := fun y => displace ((f m.1 : ℂ) * d) (rotate (Real.pi / 2) y)) m
    (fun a y => by
      show coupling _ (along (quarter p) (a • y)) = a • coupling _ (along (quarter p) y)
      rw [map_smul, map_smul])
    (fun y => by
      show coupling _ (along (quarter p) (beside m y)) = _
      rw [hm, map_smul, coupling_beside]) 4 x
  have h2 := iterate_beside (S := along (quarter p)) (A := rotate (Real.pi / 2)) m (fun a y => map_smul _ a y) hm 4 x
  have h3 : beside m ((fun y => displace ((f m.1 : ℂ) * d) (rotate (Real.pi / 2) y))^[4] x) =
      Complex.exp ((phase f d m.1 : ℝ) * Complex.I) • beside m ((rotate (Real.pi / 2))^[4] x) :=
    (congrArg (beside m) (constant_coupling_ahead shared rotate_quarter d (f m.1) x)).trans (map_smul _ _ _)
  rw [h1, h2, h3, smul_comm]

/-! ## The joint phase -/

/-- **THEOREM (the joint phase goes by the product of the energies).** Two systems together have a phase that neither has alone. -/
theorem joint_phase (d : ℂ) {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    phase (fun n => Real.log n) d (a * b) - phase (fun n => Real.log n) d a - phase (fun n => Real.log n) d b =
      -(4 * ‖d‖ ^ 2) * (Real.log a * Real.log b) := by
  have h : Real.log ((a * b : ℕ) : ℝ) = Real.log a + Real.log b := by
    rw [Nat.cast_mul, Real.log_mul (by exact_mod_cast ha) (by exact_mod_cast hb)]
  simp only [phase, h]
  ring

/-- **THEOREM (and nothing else will do).** For any coupling strength that adds and never falls with energy, the joint phase is one constant times
the product of the energies, whatever the two systems are. -/
theorem joint_phase_of_additive {f : ℕ → ℝ} (adds : ∀ m n, m ≠ 0 → n ≠ 0 → f (m * n) = f m + f n) (grows : ∀ m n, m ≠ 0 → m ≤ n → f m ≤ f n) (d : ℂ) :
    ∃ g : ℝ, 0 ≤ g ∧ ∀ a b, a ≠ 0 → b ≠ 0 → phase f d (a * b) - phase f d a - phase f d b = -g * (Real.log a * Real.log b) := by
  obtain ⟨c, hc, hf⟩ := coupling_is_energy adds grows
  refine ⟨4 * ‖d‖ ^ 2 * c ^ 2, by positivity, fun a b ha hb => ?_⟩
  simp only [phase, adds a b ha hb, hf a ha, hf b hb]
  ring

end

end DimensionalUnification.CouplingIsEnergy

#print axioms DimensionalUnification.CouplingIsEnergy.coupling_is_energy
#print axioms DimensionalUnification.CouplingIsEnergy.coupling_beside
#print axioms DimensionalUnification.CouplingIsEnergy.coupling_norm
#print axioms DimensionalUnification.CouplingIsEnergy.coupling_forward
#print axioms DimensionalUnification.CouplingIsEnergy.evolution_beside
#print axioms DimensionalUnification.CouplingIsEnergy.evolution_phase
#print axioms DimensionalUnification.CouplingIsEnergy.joint_phase
#print axioms DimensionalUnification.CouplingIsEnergy.joint_phase_of_additive
