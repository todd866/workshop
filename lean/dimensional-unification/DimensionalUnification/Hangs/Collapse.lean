import DimensionalUnification.Whole

/-!
# Where space closes up, the waves of gravity are states of the whole

Let gravity close up a small volume. Einstein's equation then leaves its shape to move freely between three walls: the billiard of Belinsky,
Khalatnikov and Lifshitz. Hartnoll and Yang (2025) found that the quantum eigenstates of this motion are given by one phase for each prime, on
oscillators of energy `log p`. Those are the primes, the energies and the phases of `Whole.lean`.
* `whole_numbers`: **the bounces off the three walls generate all of `SL(2, ℤ)`.**
* `heckeOp_wave`: the Hecke operator of the prime `p` takes the wave `n` to `p n`, and to `n / p` when there is one.
* `eigenform_is_state`: **a Hecke eigenform is a state of the whole**: its Hecke eigenvalues are those of one phase for each prime.
* `eigenform_eulerProduct`: its `L`-series is an Euler product, the partition function of free oscillators, two for each prime, of energy `log p`.
* `evolution_series`: the same series on the orbit of the whole's evolution is a product of two zeta functions. That is the series of the Eisenstein
  waves, the ones that do not vanish on the walls.
* `eigenform_not_on_orbit`: **so a cusp form, a wave that vanishes on the walls, is never on that orbit.** Its series has no pole, and that of the
  orbit has one.
* `orbit_approximates_eigenform`: yet the orbit comes as near to it as we like, on as many of its eigenvalues as we care to compare. This is so for
  every state of the whole.

**What is taken.** That Einstein's equation comes down to this motion where space closes up. That its eigenstates can be chosen to be eigenforms of
the Hecke operators as well: these are put in here, and are not made from the bounces. That their phases are real (Ramanujan's conjecture, which
Hartnoll and Yang take too). And that the `L`-series of a cusp form has no pole.

**Not shown.** To follow one small region is a partial view of the whole, and it gives one state for each region. That those are one state is not
shown.
-/

namespace DimensionalUnification.Hangs.Collapse

open DimensionalUnification.Whole

open Set Function Complex Filter Topology
open scoped UpperHalfPlane MatrixGroups LSeries.notation

noncomputable section

/-! ## The bounces -/

/-- The logarithms of the three sides of a small volume, at the depth `t` of its closing up and with the shape `z`. -/
def sides (t : ℝ) (z : ℍ) : Fin 3 → ℝ :=
  (Real.exp t / (√2 * z.im)) • ![z.re, 1 - z.re, z.re ^ 2 - z.re + z.im ^ 2]

/-- What each of the three walls does to the sides: `β₀ = 0`, `β₀ = β₁` and `β₁ = β₂`. -/
def bounce : Fin 3 → (Fin 3 → ℝ) → Fin 3 → ℝ :=
  ![fun v => ![-v 0, v 1 + 2 * v 0, v 2 + 2 * v 0], fun v => ![v 1, v 0, v 2], fun v => ![v 0, v 2, v 1]]

theorem bounce_bounce (i : Fin 3) (v : Fin 3 → ℝ) : bounce i (bounce i v) = v := by
  fin_cases i <;> ext j <;> fin_cases j <;> simp [bounce]

theorem sides_T (t : ℝ) (z : ℍ) : sides t (ModularGroup.T • z) = bounce 1 (bounce 0 (sides t z)) := by
  have h : (ModularGroup.T • z).re = 1 + z.re := by rw [UpperHalfPlane.modular_T_smul]; simp
  have h' : (ModularGroup.T • z).im = z.im := by rw [UpperHalfPlane.modular_T_smul]; simp
  simp only [sides, h, h']
  ext j
  fin_cases j <;> simp [bounce] <;> ring

theorem sides_S (t : ℝ) (z : ℍ) : sides t (ModularGroup.S • z) = bounce 0 (bounce 2 (sides t z)) := by
  have hy := z.im_ne_zero
  have hn : z.re ^ 2 + z.im ^ 2 ≠ 0 := by positivity
  have h : (ModularGroup.S • z).re = -z.re / (z.re ^ 2 + z.im ^ 2) := by
    rw [UpperHalfPlane.modular_S_smul]; simp [Complex.inv_re, Complex.normSq_apply, ← sq, neg_div]
  have h' : (ModularGroup.S • z).im = z.im / (z.re ^ 2 + z.im ^ 2) := by
    rw [UpperHalfPlane.modular_S_smul]; simp [Complex.inv_im, Complex.normSq_apply, ← sq, neg_div]
  simp only [sides, h, h']
  ext j
  fin_cases j <;> simp [bounce] <;> field_simp <;> ring

/-- A run of bounces, the last in the list first. -/
def bounces (l : List (Fin 3)) (v : Fin 3 → ℝ) : Fin 3 → ℝ := l.foldr bounce v

theorem bounces_append (l m : List (Fin 3)) (v) : bounces (l ++ m) v = bounces l (bounces m v) := List.foldr_append

theorem bounces_reverse (l : List (Fin 3)) (v) : bounces l.reverse (bounces l v) = v := by
  induction l generalizing v with
  | nil => rfl
  | cons i l ih =>
    rw [List.reverse_cons, bounces_append]
    change bounces l.reverse (bounce i (bounce i (bounces l v))) = v
    rw [bounce_bounce, ih]

/-- **THEOREM** (whole numbers from three walls). Every change of shape in `SL(2, ℤ)` is a run of bounces. -/
theorem whole_numbers (g : SL(2, ℤ)) : ∃ l, ∀ t z, sides t (g • z) = bounces l (sides t z) := by
  have hg : g ∈ Subgroup.closure {ModularGroup.S, ModularGroup.T} := by
    rw [SpecialLinearGroup.SL2Z_generators]; trivial
  induction hg using Subgroup.closure_induction with
  | mem g h =>
    rcases h with rfl | rfl
    · exact ⟨[0, 2], sides_S⟩
    · exact ⟨[1, 0], sides_T⟩
  | one => exact ⟨[], fun t z => by rw [one_smul]; rfl⟩
  | mul g h _ _ hg hh =>
    obtain ⟨l, hl⟩ := hg
    obtain ⟨m, hm⟩ := hh
    exact ⟨l ++ m, fun t z => by rw [mul_smul, hl, hm, bounces_append]⟩
  | inv g _ hg =>
    obtain ⟨l, hl⟩ := hg
    exact ⟨l.reverse, fun t z => by rw [← bounces_reverse l (sides t (g⁻¹ • z)), ← hl, smul_inv_smul]⟩

/-! ## The Hecke operator of each prime -/

/-- The wave `n` on a shape `x + i y`, with any profile `K`. -/
def shapeWave (K : ℝ → ℂ) (n : ℤ) (x y : ℝ) : ℂ := √y * K (n * y) * exp (2 * Real.pi * I * n * x)

/-- **The Hecke operator of the prime `p`.** -/
def heckeOp (p : ℕ) (f : ℝ → ℝ → ℂ) (x y : ℝ) : ℂ :=
  (f (p * x) (p * y) + ∑ j ∈ Finset.range p, f ((x + j) / p) (y / p)) / √p

/-- **THEOREM.** It takes the wave `n` to the wave `p n`, and to the wave `n / p` when there is one. -/
theorem heckeOp_wave {p : ℕ} (hp : p.Prime) (K : ℝ → ℂ) (n : ℤ) (x y : ℝ) :
    heckeOp p (shapeWave K n) x y = shapeWave K (p * n) x y + if (p : ℤ) ∣ n then shapeWave K (n / p) x y else 0 := by
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  have hpr : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  have hs : (√p : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 (Nat.cast_pos.2 hp.pos)).ne'
  have hss : (√p : ℂ) * √p = p := by exact_mod_cast Real.mul_self_sqrt (Nat.cast_nonneg p)
  have a : shapeWave K n (p * x) (p * y) = √p * shapeWave K (p * n) x y := by
    simp only [shapeWave, Real.sqrt_mul (Nat.cast_nonneg p)]
    push_cast
    rw [show (n : ℝ) * (p * y) = p * n * y by ring, show 2 * (Real.pi : ℂ) * I * n * (p * x) = 2 * Real.pi * I * (p * n) * x by ring]
    ring
  have b : ∑ j ∈ Finset.range p, shapeWave K n ((x + j) / p) (y / p) =
      √p * if (p : ℤ) ∣ n then shapeWave K (n / p) x y else 0 := by
    have e : ∀ j : ℕ, shapeWave K n ((x + j) / p) (y / p) =
        √(y / p) * K (n * (y / p)) * exp (2 * Real.pi * I * n * x / p) * exp (2 * Real.pi * I * n / p) ^ j := fun j => by
      rw [shapeWave, ← Complex.exp_nat_mul, mul_assoc _ (exp _) (exp _), ← Complex.exp_add]
      push_cast
      congr 2
      ring
    simp_rw [e, ← Finset.mul_sum]
    split_ifs with h
    · obtain ⟨m, rfl⟩ := h
      have hz : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
      have h1 : exp (2 * Real.pi * I * ((p * m : ℤ) : ℂ) / p) = 1 :=
        Complex.exp_eq_one_iff.2 ⟨m, by push_cast; field_simp⟩
      rw [h1, Int.mul_ediv_cancel_left _ hz, shapeWave, Real.sqrt_div' _ (Nat.cast_nonneg p)]
      simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      rw [show ((p * m : ℤ) : ℝ) * (y / p) = m * y by push_cast; field_simp,
        show 2 * Real.pi * I * ((p * m : ℤ) : ℂ) * x / p = 2 * Real.pi * I * m * x by push_cast; field_simp]
      push_cast
      field_simp
      rw [sq, hss]
      ring
    · have h1 : exp (2 * Real.pi * I * n / p) ≠ 1 := fun h' => h (by
        obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.1 h'
        refine ⟨m, ?_⟩
        have h2 := Complex.two_pi_I_ne_zero
        have : (n : ℂ) = p * m := by
          refine mul_left_cancel₀ h2 ?_
          rw [div_eq_iff hp0] at hm
          rw [hm]; ring
        exact_mod_cast this)
      have h2 : exp (2 * Real.pi * I * n / p) ^ p = 1 := by
        rw [← Complex.exp_nat_mul]
        exact Complex.exp_eq_one_iff.2 ⟨n, by field_simp⟩
      rw [geom_sum_eq h1, h2, sub_self, zero_div, mul_zero, mul_zero]
  rw [heckeOp, a, b, ← mul_add, mul_div_cancel_left₀ _ hs]

/-! ## A Hecke eigenform is a state of the whole -/

/-- **The multiplicative character of a state of the whole:** at `n`, the product of the phases of its prime factors. -/
def character (θ : State) : ℕ →*₀ ℂ where
  toFun n := if n = 0 then 0 else n.factorization.prod fun p k => (if h : p.Prime then ((θ ⟨p, h⟩).toCircle : ℂ) else 1) ^ k
  map_zero' := by simp
  map_one' := by simp
  map_mul' m n := by
    by_cases hm : m = 0
    · simp [hm]
    by_cases hn : n = 0
    · simp [hn]
    simp only [hm, hn, mul_eq_zero, or_self, ite_false]
    rw [Nat.factorization_mul hm hn, Finsupp.prod_add_index' (fun _ => pow_zero _) fun _ _ _ => pow_add _ _ _]

theorem character_prime (θ : State) (p : Nat.Primes) : character θ p = (θ p).toCircle := by
  simp [character, p.2.ne_zero, p.2]
  rfl

theorem character_norm (θ : State) {n : ℕ} (hn : n ≠ 0) : ‖character θ n‖ = 1 := by
  simp only [character, MonoidWithZeroHom.coe_mk, ZeroHom.coe_mk, hn, ite_false, Finsupp.prod, norm_prod, norm_pow]
  exact Finset.prod_eq_one fun p _ => by split_ifs <;> simp

theorem character_continuous (n : ℕ) : Continuous fun θ => character θ n := by
  by_cases hn : n = 0
  · simpa [hn] using continuous_const
  simp only [character, MonoidWithZeroHom.coe_mk, ZeroHom.coe_mk, hn, ite_false, Finsupp.prod]
  refine continuous_finsetProd _ fun p _ => .pow ?_ _
  split_ifs with h
  · exact continuous_subtype_val.comp (AddCircle.continuous_toCircle.comp (continuous_apply _))
  · exact continuous_const

theorem character_prime_neg (θ : State) (p : Nat.Primes) : character θ p * character (-θ) p = 1 := by
  rw [character_prime, character_prime, Pi.neg_apply, AddCircle.toCircle_neg, ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one]

/-- The Hecke eigenvalue at `n` that a state gives: the sum over all factorisations `n = a b` of the character at `a` times its conjugate at `b`. -/
def heckeEigenvalue (θ : State) (n : ℕ) : ℂ := ∑ x ∈ n.divisorsAntidiagonal, character θ x.1 * character (-θ) x.2

/-- **The Hecke eigenvalues `c n` of an eigenform**, with `c 1 = 1`. The Hecke operator of `p` multiplies the form by `c p`. Compare the
coefficients of the wave `n` on both sides, with `heckeOp_wave`, and that is `op`. -/
structure HeckeEigenform (c : ℕ → ℝ) : Prop where
  one : c 1 = 1
  op : ∀ p : Nat.Primes, ∀ n ≠ 0, c p * c n = c (p * n) + if p.val ∣ n then c (n / p) else 0
  phase : ∀ p : Nat.Primes, |c p| ≤ 2

theorem sum_dvd {p m : ℕ} (hp : p ≠ 0) (F : ℕ × ℕ → ℂ) :
    ∑ x ∈ (p * m).divisorsAntidiagonal with p ∣ x.1, F x = ∑ x ∈ m.divisorsAntidiagonal, F (p * x.1, x.2) := by
  refine Finset.sum_nbij' (fun x => (x.1 / p, x.2)) (fun x => (p * x.1, x.2)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨a, b⟩ h
    simp only [Finset.mem_filter, Nat.mem_divisorsAntidiagonal] at h ⊢
    obtain ⟨⟨h1, h2⟩, k, rfl⟩ := h
    rw [Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hp)]
    exact ⟨Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hp) (by rw [← mul_assoc, h1]), right_ne_zero_of_mul h2⟩
  · rintro ⟨a, b⟩ h
    simp only [Finset.mem_filter, Nat.mem_divisorsAntidiagonal] at h ⊢
    exact ⟨⟨by rw [mul_assoc, h.1], mul_ne_zero hp h.2⟩, dvd_mul_right _ _⟩
  · rintro ⟨a, b⟩ h
    simp only [Finset.mem_filter] at h
    simp [Nat.mul_div_cancel' h.2]
  · rintro ⟨a, b⟩ _
    simp [Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hp)]
  · rintro ⟨a, b⟩ h
    simp only [Finset.mem_filter] at h
    simp [Nat.mul_div_cancel' h.2]

theorem sum_not_dvd {p m : ℕ} (hp : p.Prime) (F : ℕ × ℕ → ℂ) :
    ∑ x ∈ (p * m).divisorsAntidiagonal with ¬ p ∣ x.1, F x = ∑ x ∈ m.divisorsAntidiagonal with ¬ p ∣ x.1, F (x.1, p * x.2) := by
  refine Finset.sum_nbij' (fun x => (x.1, x.2 / p)) (fun x => (x.1, p * x.2)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨a, b⟩ h
    simp only [Finset.mem_filter, Nat.mem_divisorsAntidiagonal] at h ⊢
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    obtain ⟨k, rfl⟩ := (hp.dvd_mul.1 (h1 ▸ dvd_mul_right p m)).resolve_left h3
    rw [Nat.mul_div_cancel_left _ hp.pos]
    exact ⟨⟨Nat.eq_of_mul_eq_mul_left hp.pos (by rw [← h1]; ring), right_ne_zero_of_mul h2⟩, h3⟩
  · rintro ⟨a, b⟩ h
    simp only [Finset.mem_filter, Nat.mem_divisorsAntidiagonal] at h ⊢
    exact ⟨⟨by rw [← h.1.1]; ring, mul_ne_zero hp.ne_zero h.1.2⟩, h.2⟩
  · rintro ⟨a, b⟩ h
    simp only [Finset.mem_filter, Nat.mem_divisorsAntidiagonal] at h
    simp [Nat.mul_div_cancel' ((hp.dvd_mul.1 (h.1.1 ▸ dvd_mul_right p m)).resolve_left h.2)]
  · rintro ⟨a, b⟩ _
    simp [Nat.mul_div_cancel_left _ hp.pos]
  · rintro ⟨a, b⟩ h
    simp only [Finset.mem_filter, Nat.mem_divisorsAntidiagonal] at h
    simp [Nat.mul_div_cancel' ((hp.dvd_mul.1 (h.1.1 ▸ dvd_mul_right p m)).resolve_left h.2)]

theorem heckeEigenvalue_one (θ : State) : heckeEigenvalue θ 1 = 1 := by simp [heckeEigenvalue]

theorem heckeEigenvalue_prime (θ : State) (p : Nat.Primes) : heckeEigenvalue θ p = character θ p + character (-θ) p := by
  rw [heckeEigenvalue, Nat.sum_divisorsAntidiagonal (fun a b => character θ a * character (-θ) b), p.2.sum_divisors]
  simp [Nat.div_self p.2.pos]

/-- The eigenvalues given by any state obey the Hecke relations. -/
theorem heckeEigenvalue_op (θ : State) (p : Nat.Primes) (n : ℕ) :
    heckeEigenvalue θ p * heckeEigenvalue θ n = heckeEigenvalue θ (p * n) + if p.val ∣ n then heckeEigenvalue θ (n / p) else 0 := by
  have h1 : heckeEigenvalue θ (p * n) = character θ p * heckeEigenvalue θ n +
      character (-θ) p * ∑ x ∈ n.divisorsAntidiagonal with ¬ p.val ∣ x.1, character θ x.1 * character (-θ) x.2 := by
    rw [heckeEigenvalue, ← Finset.sum_filter_add_sum_filter_not _ (fun x => p.val ∣ x.1), sum_dvd p.2.ne_zero, sum_not_dvd p.2, heckeEigenvalue,
      Finset.mul_sum, Finset.mul_sum]
    simp only [map_mul]
    congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by ring
  have h2 : character (-θ) p * heckeEigenvalue θ n = (if p.val ∣ n then heckeEigenvalue θ (n / p) else 0) +
      character (-θ) p * ∑ x ∈ n.divisorsAntidiagonal with ¬ p.val ∣ x.1, character θ x.1 * character (-θ) x.2 := by
    rw [heckeEigenvalue, ← Finset.sum_filter_add_sum_filter_not _ (fun x => p.val ∣ x.1), mul_add]
    congr 1
    split_ifs with h
    · obtain ⟨m, rfl⟩ := h
      rw [sum_dvd p.2.ne_zero, Nat.mul_div_cancel_left _ p.2.pos, heckeEigenvalue, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [map_mul]
      linear_combination character θ y.1 * character (-θ) y.2 * character_prime_neg θ p
    · rw [Finset.sum_eq_zero, mul_zero]
      intro x hx
      simp only [Finset.mem_filter, Nat.mem_divisorsAntidiagonal] at hx
      exact absurd (hx.2.trans ⟨x.2, hx.1.1.symm⟩) h
  rw [heckeEigenvalue_prime, h1]
  linear_combination h2

/-- **THEOREM** (an eigenform is a state of the whole). For every Hecke eigenform there is a state of the whole, a phase for each prime, that gives
its eigenvalues. -/
theorem eigenform_is_state {c : ℕ → ℝ} (h : HeckeEigenform c) : ∃ θ : State, ∀ n ≠ 0, (c n : ℂ) = heckeEigenvalue θ n := by
  let θ : State := fun p => (Real.arccos (c p / 2) : ℝ)
  have hθ : ∀ p : Nat.Primes, heckeEigenvalue θ p = c p := fun p => by
    have hc := abs_le.1 (h.phase p)
    rw [heckeEigenvalue_prime, character_prime, character_prime, Pi.neg_apply, AddCircle.toCircle_neg, Circle.coe_inv_eq_conj, Complex.add_conj]
    simp only [θ, AddCircle.toCircle_apply_mk, div_self Real.two_pi_pos.ne', one_mul, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
    rw [Real.cos_arccos (by linarith) (by linarith)]
    push_cast
    ring
  refine ⟨θ, fun n => ?_⟩
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    by_cases h1 : n = 1
    · rw [h1, h.one, heckeEigenvalue_one]; simp
    obtain ⟨p, hp, m, rfl⟩ := Nat.exists_prime_and_dvd h1
    have hm := right_ne_zero_of_mul hn
    have hlt : m < p * m := lt_mul_left (Nat.pos_of_ne_zero hm) hp.one_lt
    have e : ((c p * c m : ℝ) : ℂ) = (c (p * m) + if p ∣ m then c (m / p) else 0 : ℝ) := congrArg _ (h.op ⟨p, hp⟩ m hm)
    have e' : heckeEigenvalue θ p * heckeEigenvalue θ m = heckeEigenvalue θ (p * m) + if p ∣ m then heckeEigenvalue θ (m / p) else 0
      := heckeEigenvalue_op θ ⟨p, hp⟩ m
    rw [show heckeEigenvalue θ p = c p from hθ ⟨p, hp⟩, ← ih m hlt hm] at e'
    push_cast at e
    split_ifs at e e' with hd
    · rw [← ih (m / p) ((Nat.div_le_self _ _).trans_lt hlt)
        (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hm) hd) hp.pos).ne'] at e'
      linear_combination e' - e
    · push_cast at e
      linear_combination e' - e

/-! ## The Euler product -/

theorem character_summable (θ : State) {s : ℂ} (hs : 1 < s.re) : LSeriesSummable (character θ ·) s :=
  LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (fun _ hn => (character_norm θ hn).le) hs

theorem heckeEigenvalue_series (θ : State) {s : ℂ} (hs : 1 < s.re) :
    LSeries (heckeEigenvalue θ) s = LSeries (character θ ·) s * LSeries (character (-θ) ·) s := by
  rw [← LSeries_convolution' (character_summable θ hs) (character_summable (-θ) hs)]
  exact LSeries_congr (fun _ => by rw [LSeries.convolution_def, heckeEigenvalue]) s

/-- The `L`-series of a character is an Euler product: one oscillator for each prime. -/
theorem character_eulerProduct (θ : State) {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun p : Nat.Primes => (1 - character θ p * (p : ℂ) ^ (-s))⁻¹) (LSeries (character θ ·) s) := by
  have hs0 : s ≠ 0 := Complex.ne_zero_of_one_lt_re hs
  let f : ℕ →*₀ ℂ := character θ * riemannZetaSummandHom hs0
  have hf : ∀ n, f n = LSeries.term (character θ ·) s n := fun n => by
    by_cases hn : n = 0
    · simp [hn]
    · rw [LSeries.term_of_ne_zero hn, div_eq_mul_inv, ← cpow_neg]; rfl
  have := EulerProduct.eulerProduct_completely_multiplicative_hasProd (f := f) (by simpa only [hf] using (character_summable θ hs).norm)
  rwa [tsum_congr hf] at this

/-- **THEOREM** (the Euler product of an eigenform). Its `L`-series is the partition function of free oscillators, a pair for each prime `p`, with
energy `log p` and the phase of the whole at `p`. -/
theorem eigenform_eulerProduct {c : ℕ → ℝ} (h : HeckeEigenform c) : ∃ θ : State, ∀ s : ℂ, 1 < s.re →
    HasProd (fun p : Nat.Primes => (1 - character θ p * (p : ℂ) ^ (-s))⁻¹ * (1 - character (-θ) p * (p : ℂ) ^ (-s))⁻¹)
      (LSeries (fun n => (c n : ℂ)) s) := by
  obtain ⟨θ, hθ⟩ := eigenform_is_state h
  refine ⟨θ, fun s hs => ?_⟩
  rw [LSeries_congr (fun {n} hn => hθ n hn) s, heckeEigenvalue_series θ hs]
  exact (character_eulerProduct θ hs).mul (character_eulerProduct (-θ) hs)

/-! ## The evolution approximates every eigenform -/

theorem character_evolution (t : ℝ) {n : ℕ} (hn : n ≠ 0) : character (flow t) n = (n : ℂ) ^ (t * I) := by
  induction n using Nat.recOnMul with
  | zero => exact absurd rfl hn
  | one => simp
  | prime p hp =>
    rw [character_prime (flow t) ⟨p, hp⟩, cpow_def_of_ne_zero (Nat.cast_ne_zero.2 hn), ← Complex.natCast_log]
    simp only [flow, AddCircle.toCircle_apply_mk, div_self Real.two_pi_pos.ne', one_mul,
      Circle.coe_exp]
    push_cast
    congr 1
    ring
  | mul a b ha hb =>
    rw [map_mul, ha (left_ne_zero_of_mul hn), hb (right_ne_zero_of_mul hn), Nat.cast_mul, natCast_mul_natCast_cpow]

/-- On the orbit of the evolution the series is a product of two zeta functions. -/
theorem evolution_series (t : ℝ) {s : ℂ} (hs : 1 < s.re) :
    LSeries (heckeEigenvalue (flow t)) s = riemannZeta (s - t * I) * riemannZeta (s + t * I) := by
  have e : ∀ u : ℝ, LSeries (character (flow u) ·) s = riemannZeta (s - u * I) := fun u => by
    rw [← LSeries_one_eq_riemannZeta (by simpa using hs)]
    refine tsum_congr fun n => ?_
    by_cases hn : n = 0
    · simp [hn]
    · rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, character_evolution u hn, cpow_sub _ _ (Nat.cast_ne_zero.2 hn)]
      simp
  rw [heckeEigenvalue_series _ hs, ← flow_neg, e, e]
  push_cast
  rw [neg_mul, sub_neg_eq_add]

/-- **THEOREM** (never on the orbit). Let the `L`-series of `c` continue without a pole, as it does for a cusp form. Then `c` is not given by any
`t` of the whole's evolution. -/
theorem eigenform_not_on_orbit {c : ℕ → ℝ} {F : ℂ → ℂ} (hF : Continuous F) (h : ∀ s, 1 < s.re → F s = LSeries (fun n => (c n : ℂ)) s) (t : ℝ) :
    ∃ n ≠ 0, (c n : ℂ) ≠ heckeEigenvalue (flow t) n := by
  by_contra! e
  have key : ∀ᶠ ε : ℝ in 𝓝[>] 0, F (1 + t * I + ε) = riemannZeta (1 + ε) * riemannZeta (1 + 2 * t * I + ε) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hs : 1 < (1 + t * I + ε : ℂ).re := by simpa using hε
    rw [h _ hs, LSeries_congr (fun {n} hn => e n hn), evolution_series t hs]
    congr 2 <;> ring
  have small : Tendsto (fun ε : ℝ => (ε : ℂ)) (𝓝[>] 0) (𝓝 0) :=
    (Complex.continuous_ofReal.tendsto' 0 0 ofReal_zero).mono_left nhdsWithin_le_nhds
  have pole : Tendsto (fun ε : ℝ => (ε : ℂ) * riemannZeta (1 + ε)) (𝓝[>] 0) (𝓝 1) := by
    have : Tendsto (fun ε : ℝ => (1 + ε : ℂ)) (𝓝[>] 0) (𝓝[≠] 1) := tendsto_nhdsWithin_iff.2
      ⟨by simpa using small.const_add 1, by filter_upwards [self_mem_nhdsWithin] with ε hε; simpa using (ne_of_gt hε)⟩
    simpa [Function.comp_def] using riemannZeta_residue_one.comp this
  have hF' : Tendsto (fun ε : ℝ => (ε : ℂ) * F (1 + t * I + ε)) (𝓝[>] 0) (𝓝 0) := by
    simpa using small.mul ((hF.tendsto _).comp (small.const_add (1 + t * I)))
  by_cases ht : t = 0
  · have a := small.mul hF'
    have b := pole.mul pole
    refine zero_ne_one (α := ℂ) (by simpa using tendsto_nhds_unique_of_eventuallyEq a b ?_)
    filter_upwards [key] with ε hε
    rw [hε, ht]
    simp only [ofReal_zero, mul_zero, zero_mul, add_zero]
    ring
  · have h1 : (1 + 2 * t * I : ℂ) ≠ 1 := by simp [ht]
    have c1 : Tendsto (fun ε : ℝ => riemannZeta (1 + 2 * t * I + ε)) (𝓝[>] 0) (𝓝 (riemannZeta (1 + 2 * t * I))) :=
      (differentiableAt_riemannZeta h1).continuousAt.tendsto.comp (by simpa using small.const_add (1 + 2 * t * I))
    refine riemannZeta_ne_zero_of_one_le_re (s := 1 + 2 * t * I) (by simp) ?_
    have := tendsto_nhds_unique_of_eventuallyEq hF' (pole.mul c1) (by filter_upwards [key] with ε hε; rw [hε]; ring)
    simpa using this.symm

/-- **THEOREM** (the evolution approximates every eigenform). Compare as many of its eigenvalues as we care to, as closely as we like. There is a
`t` of the whole's own evolution that gives the same. -/
theorem orbit_approximates_eigenform {c : ℕ → ℝ} (h : HeckeEigenform c) (N : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ t, ∀ n ≤ N, n ≠ 0 → ‖(c n : ℂ) - heckeEigenvalue (flow t) n‖ < ε := by
  obtain ⟨θ, hθ⟩ := eigenform_is_state h
  have cont : ∀ n, Continuous fun η => heckeEigenvalue η n := fun n =>
    continuous_finsetSum _ fun x _ => (character_continuous x.1).mul ((character_continuous x.2).comp continuous_neg)
  obtain ⟨_, ht, t, -, rfl⟩ := (dense_flow_tail 0).inter_open_nonempty
    (⋂ n ∈ Finset.range (N + 1), {η | ‖heckeEigenvalue θ n - heckeEigenvalue η n‖ < ε})
    (isOpen_biInter_finset fun n _ => isOpen_lt (continuous_const.sub (cont n)).norm continuous_const)
    ⟨θ, by simp [hε]⟩
  refine ⟨t, fun n hn h0 => ?_⟩
  rw [hθ n h0]
  exact mem_iInter₂.1 ht n (Finset.mem_range.2 (Nat.lt_succ_of_le hn))

end

end DimensionalUnification.Hangs.Collapse

#print axioms DimensionalUnification.Hangs.Collapse.whole_numbers
#print axioms DimensionalUnification.Hangs.Collapse.heckeOp_wave
#print axioms DimensionalUnification.Hangs.Collapse.eigenform_is_state
#print axioms DimensionalUnification.Hangs.Collapse.eigenform_eulerProduct
#print axioms DimensionalUnification.Hangs.Collapse.eigenform_not_on_orbit
#print axioms DimensionalUnification.Hangs.Collapse.orbit_approximates_eigenform
