import DimensionalUnification.Core.Heat
import DimensionalUnification.Core.Horizon

/-!
# Core 3 of 3, the chain: a quantum record, its heat, and Einstein's equation

One theorem in which each step is about what the step before it defines.

1. **Quantum.** A reversible copy (`copy`, an isometry) correlates a system with a record. The record's own state is then
   diagonal, with the Born weights on the diagonal (`record_is_diagonal`). `bornDist` is that diagonal.
2. **Heat.** Clearing the record costs heat, at least `kT` times its entropy: the second law for the process that takes
   `bornDist` to one blank state. What is paid beyond that is `waste`.
3. **Gravity.** If the area of a horizon counts what crossings register there, then no crossing wastes heat **exactly when**
   Einstein's equation holds (`einstein_iff_nothing_wasted`).

**What goes in** (the fields of `Registers`, and `S6.SpacetimeHorizonField`):
* `heat_eq`: the heat through the horizon is the heat of clearing the record of that crossing.
* `area_counts`: `η δA` is the entropy that the crossing registers.
* the horizon kinematics of `SpacetimeHorizonField`: flux, Unruh temperature, focusing, Bianchi identity, conserved `T`.

A result belongs in the core only if this theorem needs it. Everything else imports the core, and either derives one of the
inputs above or follows from the theorem.
-/

namespace DimensionalUnification.Chain

open DimensionalUnification.S0 DimensionalUnification.S3 DimensionalUnification.S6
open Matrix
open scoped ComplexConjugate

noncomputable section

/-! ## 1. Quantum: a reversible copy leaves a diagonal record -/

section Quantum

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-- The reversible copy `|i⟩ ↦ |i⟩|i⟩`, system first and record second. -/
def copy : Matrix (Ω × Ω) Ω ℂ := fun x i => if x = (i, i) then 1 else 0

/-- The copy is an isometry: it loses nothing. -/
theorem copy_isometry : ((copy : Matrix (Ω × Ω) Ω ℂ)ᴴ * (copy : Matrix (Ω × Ω) Ω ℂ) : Matrix Ω Ω ℂ) = 1 := by
  refine Matrix.ext fun i j => ?_
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [conjTranspose_apply, copy]
  by_cases h : i = j
  · subst h; simp
  · rw [ite_eq_right h]
    refine Finset.sum_eq_zero fun x _ => ?_
    by_cases hx : x = (i, i)
    · have : x ≠ (j, j) := fun e => h (congrArg Prod.fst (hx.symm.trans e))
      simp [this]
    · simp [hx]

/-- The record's own state after the copy: the system is traced out. -/
def recordState (ψ : Ω → ℂ) : Matrix Ω Ω ℂ :=
  fun a b => ∑ s, (copy *ᵥ ψ) (s, a) * conj ((copy *ᵥ ψ) (s, b))

/-- The Born weights of a unit vector. -/
def bornDist (ψ : Ω → ℂ) (h : ∑ i, Complex.normSq (ψ i) = 1) : ProbDist Ω where
  prob i := Complex.normSq (ψ i)
  nonneg _ := Complex.normSq_nonneg _
  sum_eq_one := h

/-- **The record is diagonal, with the Born weights.** The coherences are gone from it although the copy is reversible. -/
theorem record_is_diagonal (ψ : Ω → ℂ) (h : ∑ i, Complex.normSq (ψ i) = 1) :
    recordState ψ = diagonal fun i => ((bornDist ψ h).prob i : ℂ) := by
  have key : ∀ s a, (copy *ᵥ ψ) (s, a) = if s = a then ψ a else 0 := by
    intro s a
    simp only [mulVec, dotProduct, copy, Prod.mk.injEq]
    by_cases hs : s = a
    · subst hs; simp
    · rw [ite_eq_right hs]
      refine Finset.sum_eq_zero fun i _ => ?_
      have : ¬(s = i ∧ a = i) := fun e => hs (e.1.trans e.2.symm)
      simp [this]
  ext a b
  simp only [recordState, key, diagonal_apply, bornDist]
  by_cases hab : a = b
  · subst hab; simp [Complex.mul_conj]
  · rw [ite_eq_right hab]
    refine Finset.sum_eq_zero fun s _ => ?_
    by_cases hs : s = a
    · have : s ≠ b := fun e => hab (hs.symm.trans e)
      simp [this]
    · simp [hs]

end Quantum

/-! ## 2. Heat: clearing the record -/

/-- One crossing: a quantum state is copied into a record, and the record is cleared against a bath. -/
structure Crossing (bath : ThermalBath) where
  n : ℕ
  ψ : Fin n → ℂ
  unit : ∑ i, Complex.normSq (ψ i) = 1
  blank : Fin n
  clear : ThermodynamicProcess (Fin n) bath
  starts : clear.initial = bornDist ψ unit
  ends : clear.final = ProbDist.pointMass blank

namespace Crossing

variable {bath : ThermalBath} (X : Crossing bath)

/-- The entropy that the crossing registers. -/
def registered : ℝ := shannonEntropy (bornDist X.ψ X.unit)

/-- The heat paid beyond the least possible. -/
def waste : ℝ := X.clear.heat - bath.kT * X.registered

/-- The second law: waste is never negative. -/
theorem waste_nonneg : 0 ≤ X.waste := by
  have h := X.clear.second_law
  rw [X.starts, X.ends, shannonEntropy_pointMass, sub_zero] at h
  exact sub_nonneg.mpr h

end Crossing

/-! ## 3. Gravity: Einstein's equation says that nothing is wasted -/

/-- The bath that a horizon supplies, at its Unruh temperature. -/
def horizonBath {d : ℕ} (H : HorizonGeometry d) : ThermalBath where
  kT := H.TU
  hkT := by
    rw [H.unruh_temp]
    exact div_pos (mul_pos H.ħ_pos H.κ_pos) (mul_pos two_pos Real.pi_pos)

/-- **The two inputs that join quantum, heat and geometry.** -/
structure Registers {M : Type*} {d : ℕ} (F : SpacetimeHorizonField M d) where
  /-- What crosses the horizon at `x` along the null direction `k`. -/
  crossing : ∀ x k, IsNull k → Crossing (horizonBath (F.horizon x))
  /-- The heat through the horizon is the heat of clearing the record. -/
  heat_eq : ∀ x k hk, (F.horizon x).deltaQ k = (crossing x k hk).clear.heat
  /-- Area counts what is registered. -/
  area_counts : ∀ x k hk, F.η * (F.horizon x).deltaA k = (crossing x k hk).registered

namespace Registers

variable {M : Type*} {d : ℕ} {F : SpacetimeHorizonField M d} (R : Registers F)

/-- The waste of a crossing is the amount by which the Clausius relation fails. -/
theorem waste_eq (x : M) (k : Fin d → ℝ) (hk : IsNull k) :
    (R.crossing x k hk).waste =
      (F.horizon x).deltaQ k - (F.horizon x).TU * F.η * (F.horizon x).deltaA k := by
  rw [Crossing.waste, ← R.heat_eq, ← R.area_counts, mul_assoc]
  rfl

/-- **The chain.** Let area count what quantum crossings register. Then no crossing wastes heat exactly when Einstein's
equation holds, with one `Λ` and with `G = 1/(4ħη)`. -/
theorem einstein_iff_nothing_wasted (hd : 3 ≤ d) :
    (∀ x k hk, (R.crossing x k hk).waste = 0) ↔
      ∃ Λ : ℝ, ∀ x : M,
        F.R x - ((1 / 2 : ℝ) * minkowskiTrace (F.R x)) • minkowskiMatrix d + Λ • minkowskiMatrix d =
          (8 * Real.pi * newtonG F.ħ F.η) • F.T x := by
  rw [← clausius_iff_einstein_standard hd F]
  simp only [R.waste_eq, sub_eq_zero]

end Registers

/-! ## The inputs hold together -/

/-- Every nonnegative number is the entropy of the record of some finite quantum state. -/
theorem exists_registered {s : ℝ} (hs : 0 ≤ s) :
    ∃ (n : ℕ) (ψ : Fin n → ℂ) (h : ∑ i, Complex.normSq (ψ i) = 1), 0 < n ∧ shannonEntropy (bornDist ψ h) = s := by
  obtain ⟨m, hm⟩ := exists_nat_gt (Real.exp s)
  let q : ℝ → Fin (m + 1) → ℝ := fun t i => (1 - t) * (if i = 0 then 1 else 0) + t * (1 / ((m : ℝ) + 1))
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  let f : ℝ → ℝ := fun t => ∑ i, Real.negMulLog (q t i)
  have hf : ContinuousOn f (Set.Icc 0 1) := by
    refine Continuous.continuousOn ?_
    exact continuous_finsetSum _ fun i _ => Real.continuous_negMulLog.comp (by fun_prop)
  have h0 : f 0 = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hi : i = 0 <;> simp [q, hi]
  have h1 : s ≤ f 1 := by
    have : f 1 = Real.log ((m : ℝ) + 1) := by
      simp only [f, q, sub_self, zero_mul, one_mul, zero_add, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Real.negMulLog, one_div, Real.log_inv]
      push_cast
      field_simp
    rw [this, Real.le_log_iff_exp_le hm1]
    linarith
  obtain ⟨t, ht, hft⟩ := intermediate_value_Icc zero_le_one hf ⟨h0.le.trans hs, h1⟩
  have hq : ∀ i, 0 ≤ q t i := fun i =>
    add_nonneg (mul_nonneg (by linarith [ht.2]) (by split_ifs <;> norm_num)) (mul_nonneg ht.1 (by positivity))
  have hn : ∀ i, Complex.normSq ((Real.sqrt (q t i) : ℝ) : ℂ) = q t i := fun i => by
    rw [Complex.normSq_ofReal, Real.mul_self_sqrt (hq i)]
  have hsum : ∑ i, q t i = 1 := by
    simp only [q, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    field_simp
    ring
  refine ⟨m + 1, fun i => ((Real.sqrt (q t i) : ℝ) : ℂ), by simp only [hn, hsum], Nat.succ_pos _, ?_⟩
  rw [← hft]
  simp only [shannonEntropy, bornDist, hn, f, Real.negMulLog, ← Finset.sum_neg_distrib, neg_mul]

/-- **THEOREM** (nothing is lost). Wherever heat balances area (which is Einstein's equation, by `clausius_iff_einstein_standard`) and area
does not shrink, there are crossings that area counts, and none of them wastes heat. `Expanding.registers_hold` is a whole universe of them. -/
theorem exists_registers {M : Type*} {d : ℕ} {F : SpacetimeHorizonField M d}
    (hQ : ∀ x k, IsNull k → (F.horizon x).deltaQ k = (F.horizon x).TU * F.η * (F.horizon x).deltaA k)
    (hA : ∀ x k, IsNull k → 0 ≤ (F.horizon x).deltaA k) : ∃ R : Registers F, ∀ x k hk, (R.crossing x k hk).waste = 0 := by
  have key : ∀ x k, IsNull k → ∃ X : Crossing (horizonBath (F.horizon x)),
      X.registered = F.η * (F.horizon x).deltaA k ∧ X.clear.heat = (F.horizon x).deltaQ k := fun x k hk => by
    obtain ⟨n, ψ, h, hn, hH⟩ := exists_registered (mul_nonneg F.η_pos.le (hA x k hk))
    exact ⟨{ n := n, ψ := ψ, unit := h, blank := ⟨0, hn⟩
             clear := { initial := bornDist ψ h, final := ProbDist.pointMass ⟨0, hn⟩, heat := (F.horizon x).deltaQ k
                        second_law := by rw [shannonEntropy_pointMass, sub_zero, hH, hQ x k hk, mul_assoc]; rfl }
             starts := rfl, ends := rfl }, hH, rfl⟩
  choose X hX hH using key
  let R : Registers F := ⟨X, fun x k hk => (hH x k hk).symm, fun x k hk => (hX x k hk).symm⟩
  exact ⟨R, fun x k hk => by rw [R.waste_eq, hQ x k hk, sub_self]⟩

end

end DimensionalUnification.Chain

#print axioms DimensionalUnification.Chain.copy_isometry
#print axioms DimensionalUnification.Chain.record_is_diagonal
#print axioms DimensionalUnification.Chain.Registers.einstein_iff_nothing_wasted
#print axioms DimensionalUnification.Chain.exists_registers
