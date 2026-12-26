import Unification.RegistrationHeat.Oscillator

/-!
# The quantum form: a pinching produces at most the label's information

This is the quantum-mechanical form of the oscillator result in `RegistrationHeat/Oscillator.lean`.
It uses the standard finite-dimensional formalism (density matrices, the spectral theorem, von
Neumann entropy as in `MeasurementAsErasure`).

**The bound** (`vonNeumann_pinch_sub_le`, THEOREM). For a density matrix `ρ` and a pinching `P`
onto blocks `blk` with block distribution `p` (`MeasurementAsErasure.blockDist`),
`S(P ρ) − S(ρ) ≤ H(p)`. A pinching is an instrument whose operators are the block projectors, and the
bound holds for every instrument (`vonNeumann_kraus_sub_le`, THEOREM): for operators `K_b` with
`Σ_b K_bᴴ K_b = 1` (`KrausFamily`), the state `Σ_b K_b ρ K_bᴴ` (`krausDensity`) and the outcome law
`p(b) = tr(K_b ρ K_bᴴ)` (`krausDist`), `S(Σ_b K_b ρ K_bᴴ) − S(ρ) ≤ H(p)`. Proof: `X` with columns
`K_b U √λⱼ eⱼ` (`ρ = U Λ Uᴴ`) has `X Xᴴ = Σ_b K_b ρ K_bᴴ`; `Xᴴ X` has the same nonzero spectrum
(`Matrix.charpoly_mul_comm'`) and diagonal `r(j, b)`, with marginals `λ` (completeness) and `p`
(cyclicity of the trace); so `S = S(Xᴴ X) ≤ H(r) ≤ H(λ) + H(p)` (`vonNeumann_pinch_ge`,
`shannonEntropy_le_add_marginals`). No strong subadditivity of quantum entropy is used.

**On the torus** (`torus_collapse_entropy_le`). For a state coupled to the prime whole through
characters `κ`, the collapse onto a cut is the pinching onto label blocks followed by the retained
phases (`collapse_coupledModes`); its von Neumann entropy exceeds that of the state by at most the
label information `labelInfo s κ`. The blocks of the pinching are the labels the whole defines.

**The quantum history's Clausius relation** (`RecordedQuantumHistory`, `quantum_clausius`). Let the
label of each pinching of a `QuantumHistory` enter a record of capacity `|R|` as in
`RecordHistory` (fresh labels). Then between steps `p ≤ q` the heat exported is at least
`k_B T` times the von Neumann entropy produced minus the record's entropy gain
(`quantum_clausius`), so at least `k_B T (ΔS − ln |R|)` (`quantum_clausius_sub_capacity`), and once
the record is full at least `k_B T ΔS`, the heat of the reversible ledger `quantumHeat`
(`quantum_clausius_of_full`). The equality ledger is the floor; the inequality is proved from the
second law and the bound above.
-/

namespace Unification.RegistrationCore

open MeasurementAsErasure Matrix Landauer Finset Polynomial
open scoped ComplexOrder MatrixOrder

noncomputable section

/-! ## Spectral entropy -/

section Spectral

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The entropy of the spectrum of a Hermitian matrix. -/
def specEntropy {A : Matrix ι ι ℂ} (hA : A.IsHermitian) : ℝ :=
  ∑ i, Real.negMulLog (hA.eigenvalues i)

theorem vonNeumannEntropy_eq_specEntropy (ρ : DensityMatrix ι) :
    vonNeumannEntropy ρ = specEntropy ρ.isHermitian := rfl

theorem specEntropy_congr {A B : Matrix ι ι ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (h : A = B) : specEntropy hA = specEntropy hB := by
  subst h; rfl

theorem specEntropy_eq_roots {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    specEntropy hA = (A.charpoly.roots.map (fun z => Real.negMulLog z.re)).sum := by
  rw [hA.roots_charpoly_eq_eigenvalues, Multiset.map_map]
  unfold specEntropy
  rw [Finset.sum_eq_multiset_sum]
  congr 1

theorem roots_sum_X_pow_mul (M : Matrix κ κ ℂ) (c : ℕ) :
    ((X ^ c * M.charpoly).roots.map (fun z : ℂ => Real.negMulLog z.re)).sum =
      (M.charpoly.roots.map (fun z => Real.negMulLog z.re)).sum := by
  rw [roots_mul (mul_ne_zero (pow_ne_zero _ X_ne_zero) M.charpoly_monic.ne_zero), roots_X_pow,
    Multiset.map_add, Multiset.sum_add, Multiset.map_nsmul, Multiset.map_singleton,
    Multiset.sum_nsmul, Multiset.sum_singleton]
  simp

/-- **THEOREM**. `X Xᴴ` and `Xᴴ X` have the same spectral entropy, for any rectangular `X`. -/
theorem specEntropy_mul_conjTranspose (X : Matrix ι κ ℂ) :
    specEntropy (isHermitian_mul_conjTranspose_self X) =
      specEntropy (isHermitian_conjTranspose_mul_self X) := by
  rw [specEntropy_eq_roots, specEntropy_eq_roots, ← roots_sum_X_pow_mul _ (Fintype.card κ),
    charpoly_mul_comm' X Xᴴ, roots_sum_X_pow_mul]

/-- **THEOREM**. A diagonal matrix with real entries `d` has spectral entropy `Σ negMulLog dᵢ`. -/
theorem specEntropy_diagonal (d : ι → ℝ) (h : (diagonal (fun i => (d i : ℂ))).IsHermitian) :
    specEntropy h = ∑ i, Real.negMulLog (d i) := by
  rw [specEntropy_eq_roots, charpoly_diagonal]
  have : (∏ i, (X - C ((d i : ℂ)))) =
      ((univ.val.map (fun i => (d i : ℂ))).map (fun a => X - C a)).prod := by
    rw [Multiset.map_map, Finset.prod_eq_multiset_prod]; rfl
  rw [this, roots_multiset_prod_X_sub_C, Multiset.map_map, Finset.sum_eq_multiset_sum]
  congr 1

end Spectral

/-! ## The diagonal distribution of a state -/

section Diag

variable {ι β : Type*} [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β]

/-- The diagonal of a density matrix as a distribution on the basis. -/
def diagDist (ρ : DensityMatrix ι) : ProbDist ι where
  prob i := (ρ.mat i i).re
  nonneg i := (ρ.diag_nonneg_re i).1
  sum_eq_one := by
    have h := congrArg Complex.re ρ.trace_eq_one
    simpa [Matrix.trace, Complex.re_sum] using h

/-- **THEOREM**. Pinching onto single basis states gives the diagonal; its entropy is the
Shannon entropy of the diagonal distribution. -/
theorem vonNeumann_pinch_id (ρ : DensityMatrix ι) :
    vonNeumannEntropy (pinchDensity (fun i : ι => i) ρ) = shannonEntropy (diagDist ρ) := by
  have hmat : (pinchDensity (fun i : ι => i) ρ).mat =
      diagonal (fun i => (((diagDist ρ).prob i : ℝ) : ℂ)) := by
    ext i j
    rw [pinchDensity_mat, pinch_apply]
    by_cases h : i = j
    · subst h; simp [diagDist, ρ.diag_eq_ofReal]
    · simp [h]
  rw [vonNeumannEntropy_eq_specEntropy,
    specEntropy_congr _ (hmat ▸ (pinchDensity (fun i : ι => i) ρ).isHermitian) hmat,
    specEntropy_diagonal]
  rfl

/-- **THEOREM**. The block distribution is the image of the diagonal distribution under the
block map. -/
theorem blockDist_eq_pushDist (blk : ι → β) (ρ : DensityMatrix ι) :
    blockDist blk ρ = pushDist blk (diagDist ρ) := by
  ext b
  rw [blockDist_prob, trace_blockProj_mul, pushDist_prob, Complex.re_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> simp [diagDist]

theorem pushDist_fst_prob {α γ : Type*} [Fintype α] [Fintype γ] [DecidableEq α]
    (J : ProbDist (α × γ)) (a : α) : (pushDist Prod.fst J).prob a = ∑ c, J.prob (a, c) := by
  rw [pushDist_prob, Finset.sum_filter, Fintype.sum_prod_type]
  have : ∀ x : α, (∑ y : γ, if (x, y).1 = a then J.prob (x, y) else 0) =
      if x = a then ∑ y, J.prob (x, y) else 0 := fun x => by
    by_cases h : x = a <;> simp [h]
  simp_rw [this]
  simp

theorem pushDist_snd_prob {α γ : Type*} [Fintype α] [Fintype γ] [DecidableEq γ]
    (J : ProbDist (α × γ)) (c : γ) : (pushDist Prod.snd J).prob c = ∑ a, J.prob (a, c) := by
  rw [pushDist_prob, Finset.sum_filter, Fintype.sum_prod_type]
  simp

end Diag

/-! ## The bound, for any instrument -/

theorem densityMatrix_ext {ι : Type*} [Fintype ι] [DecidableEq ι] {ρ σ : DensityMatrix ι}
    (h : ρ.mat = σ.mat) : ρ = σ := by
  cases ρ; cases σ; subst h; rfl

section Bound

variable {ι β : Type*} [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β]

theorem eigenvalues_nonneg (ρ : DensityMatrix ι) (j : ι) : 0 ≤ ρ.isHermitian.eigenvalues j :=
  ρ.posSemidef.eigenvalues_nonneg j

theorem sqrt_mul_star (ρ : DensityMatrix ι) (j : ι) :
    ((Real.sqrt (ρ.isHermitian.eigenvalues j) : ℝ) : ℂ) *
      star ((Real.sqrt (ρ.isHermitian.eigenvalues j) : ℝ) : ℂ) =
      ((ρ.isHermitian.eigenvalues j : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (eigenvalues_nonneg ρ j)]

/-- A family of Kraus operators: `Σ_b K_bᴴ K_b = 1`. -/
structure KrausFamily (ι β : Type*) [Fintype ι] [DecidableEq ι] [Fintype β] where
  /-- The operator of outcome `b`. -/
  op : β → Matrix ι ι ℂ
  complete : ∑ b, (op b)ᴴ * op b = 1

variable (K : KrausFamily ι β) (ρ : DensityMatrix ι)

/-- The matrix `K_b U √Λ`, `ρ = U Λ Uᴴ`. -/
def krausFactor (b : β) : Matrix ι ι ℂ :=
  K.op b * ρ.isHermitian.eigenvectorUnitary.val *
    diagonal (fun j => ((Real.sqrt (ρ.isHermitian.eigenvalues j) : ℝ) : ℂ))

/-- The matrix with columns `K_b U √Λ eⱼ`, indexed by `(j, b)`. -/
def krausBranch : Matrix ι (ι × β) ℂ := fun i x => krausFactor K ρ x.2 i x.1

theorem sqrtDiag_mul_conjTranspose :
    diagonal (fun j => ((Real.sqrt (ρ.isHermitian.eigenvalues j) : ℝ) : ℂ)) *
        (diagonal (fun j => ((Real.sqrt (ρ.isHermitian.eigenvalues j) : ℝ) : ℂ)))ᴴ =
      diagonal (fun j => ((ρ.isHermitian.eigenvalues j : ℝ) : ℂ)) := by
  rw [diagonal_conjTranspose, diagonal_mul_diagonal]
  congr 1; ext j
  exact sqrt_mul_star ρ j

theorem spectral_mat :
    ρ.mat = ρ.isHermitian.eigenvectorUnitary.val *
      diagonal (fun j => ((ρ.isHermitian.eigenvalues j : ℝ) : ℂ)) *
        (ρ.isHermitian.eigenvectorUnitary.val)ᴴ := by
  have hspec : ρ.mat = ρ.isHermitian.eigenvectorUnitary.val *
      diagonal (RCLike.ofReal ∘ ρ.isHermitian.eigenvalues) *
        star ρ.isHermitian.eigenvectorUnitary.val := by
    simpa [Unitary.conjStarAlgAut_apply] using ρ.isHermitian.spectral_theorem
  conv_lhs => rw [hspec]
  rw [star_eq_conjTranspose]
  rfl

omit [DecidableEq ι] in
theorem factor_gram {K U D L : Matrix ι ι ℂ} (h : D * Dᴴ = L) :
    K * U * D * (K * U * D)ᴴ = K * (U * L * Uᴴ) * Kᴴ := by
  rw [conjTranspose_mul, conjTranspose_mul, ← h]
  simp only [Matrix.mul_assoc]

omit [DecidableEq β] in
theorem krausFactor_mul_conjTranspose (b : β) :
    krausFactor K ρ b * (krausFactor K ρ b)ᴴ = K.op b * ρ.mat * (K.op b)ᴴ := by
  unfold krausFactor
  conv_rhs => rw [spectral_mat ρ]
  exact factor_gram (sqrtDiag_mul_conjTranspose ρ)

omit [DecidableEq β] in
theorem krausBranch_mul_conjTranspose :
    krausBranch K ρ * (krausBranch K ρ)ᴴ = ∑ b, K.op b * ρ.mat * (K.op b)ᴴ := by
  ext i k
  rw [Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← krausFactor_mul_conjTranspose, Matrix.mul_apply]
  rfl

/-- The state after the instrument: `Σ_b K_b ρ K_bᴴ`. -/
def krausDensity : DensityMatrix ι where
  mat := ∑ b, K.op b * ρ.mat * (K.op b)ᴴ
  posSemidef := by
    rw [← krausBranch_mul_conjTranspose]; exact posSemidef_self_mul_conjTranspose _
  trace_eq_one := by
    rw [Matrix.trace_sum]
    have : ∀ b, (K.op b * ρ.mat * (K.op b)ᴴ).trace = ((K.op b)ᴴ * K.op b * ρ.mat).trace := by
      intro b; rw [Matrix.trace_mul_comm, Matrix.mul_assoc]
    simp_rw [this]
    rw [← Matrix.trace_sum, ← Finset.sum_mul, K.complete, Matrix.one_mul, ρ.trace_eq_one]

/-- The outcome distribution `p(b) = tr(K_b ρ K_bᴴ)`. -/
def krausDist : ProbDist β where
  prob b := ((K.op b * ρ.mat * (K.op b)ᴴ).trace).re
  nonneg b := (Complex.nonneg_iff.1
    (ρ.posSemidef.mul_mul_conjTranspose_same (K.op b)).trace_nonneg).1
  sum_eq_one := by
    rw [← Complex.re_sum, ← Matrix.trace_sum]
    change ((krausDensity K ρ).mat.trace).re = 1
    rw [(krausDensity K ρ).trace_eq_one, Complex.one_re]

/-- `Xᴴ X` as a density matrix on (eigen-index, outcome). -/
def krausGram : DensityMatrix (ι × β) where
  mat := (krausBranch K ρ)ᴴ * krausBranch K ρ
  posSemidef := posSemidef_conjTranspose_mul_self _
  trace_eq_one := by
    rw [Matrix.trace_mul_comm, krausBranch_mul_conjTranspose]
    exact (krausDensity K ρ).trace_eq_one

theorem krausGram_diag (j : ι) (b : β) :
    (diagDist (krausGram K ρ)).prob (j, b) =
      (((krausFactor K ρ b)ᴴ * krausFactor K ρ b) j j).re := by
  simp only [diagDist, krausGram, Matrix.mul_apply, conjTranspose_apply, krausBranch]

omit [DecidableEq β] in
theorem sum_factor_gram (Kop : β → Matrix ι ι ℂ) (hK : ∑ b, (Kop b)ᴴ * Kop b = 1)
    (U D : Matrix ι ι ℂ) (hU : Uᴴ * U = 1) :
    ∑ b, (Kop b * U * D)ᴴ * (Kop b * U * D) = Dᴴ * D := by
  have h : ∀ b, (Kop b * U * D)ᴴ * (Kop b * U * D) = (Dᴴ * Uᴴ) * ((Kop b)ᴴ * Kop b) * (U * D) := by
    intro b; simp only [conjTranspose_mul, Matrix.mul_assoc]
  rw [Finset.sum_congr rfl (fun b _ => h b), ← Finset.sum_mul, ← Finset.mul_sum, hK,
    Matrix.mul_one]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Uᴴ, hU, Matrix.one_mul]

theorem krausGram_fst (j : ι) :
    (fstDist (diagDist (krausGram K ρ))).prob j = ρ.isHermitian.eigenvalues j := by
  unfold fstDist
  rw [pushDist_fst_prob]
  simp_rw [krausGram_diag]
  rw [← Complex.re_sum]
  have hU : (ρ.isHermitian.eigenvectorUnitary.val)ᴴ * ρ.isHermitian.eigenvectorUnitary.val = 1 :=
    ρ.isHermitian.eigenvectorUnitary.2.1
  have hsum := sum_factor_gram K.op K.complete _
    (diagonal (fun j => ((Real.sqrt (ρ.isHermitian.eigenvalues j) : ℝ) : ℂ))) hU
  have e : ∑ b, ((krausFactor K ρ b)ᴴ * krausFactor K ρ b) j j =
      (∑ b, (krausFactor K ρ b)ᴴ * krausFactor K ρ b) j j := by rw [Matrix.sum_apply]
  rw [e]
  unfold krausFactor
  rw [hsum, diagonal_conjTranspose, diagonal_mul_diagonal, diagonal_apply_eq, Pi.star_apply,
    mul_comm, sqrt_mul_star, Complex.ofReal_re]

theorem krausGram_snd : sndDist (diagDist (krausGram K ρ)) = krausDist K ρ := by
  ext b
  unfold sndDist
  rw [pushDist_snd_prob]
  simp_rw [krausGram_diag]
  rw [← Complex.re_sum]
  change (((krausFactor K ρ b)ᴴ * krausFactor K ρ b).trace).re = _
  rw [Matrix.trace_mul_comm, krausFactor_mul_conjTranspose]
  rfl

/-- **THEOREM** (an instrument produces at most its outcome's information). For any family of
Kraus operators, `S(Σ_b K_b ρ K_bᴴ) − S(ρ) ≤ H(p)`, `p(b) = tr(K_b ρ K_bᴴ)`. -/
theorem vonNeumann_kraus_sub_le :
    vonNeumannEntropy (krausDensity K ρ) - vonNeumannEntropy ρ ≤
      shannonEntropy (krausDist K ρ) := by
  set G := krausGram K ρ
  have h1 : vonNeumannEntropy (krausDensity K ρ) = vonNeumannEntropy G := by
    rw [vonNeumannEntropy_eq_specEntropy, vonNeumannEntropy_eq_specEntropy,
      specEntropy_congr _ (isHermitian_mul_conjTranspose_self (krausBranch K ρ))
        (by rw [krausBranch_mul_conjTranspose]; rfl),
      specEntropy_mul_conjTranspose]
    rfl
  have h2 : vonNeumannEntropy G ≤ shannonEntropy (diagDist G) := by
    rw [← vonNeumann_pinch_id]; exact vonNeumann_pinch_ge _ _
  have h3 := shannonEntropy_le_add_marginals (diagDist G)
  have h4 : shannonEntropy (fstDist (diagDist G)) = vonNeumannEntropy ρ := by
    unfold shannonEntropy vonNeumannEntropy
    exact Finset.sum_congr rfl fun j _ => by rw [krausGram_fst]
  rw [krausGram_snd] at h3
  linarith

/-! ## A pinching is one instrument -/

theorem sum_blockProj_sq (blk : ι → β) :
    ∑ x, (blockProj blk x)ᴴ * blockProj blk x = 1 := by
  simp_rw [blockProj_conjTranspose, blockProj_mul_same]
  exact sum_blockProj blk

/-- A pinching as an instrument: its operators are the block projectors. -/
def pinchKraus (blk : ι → β) : KrausFamily ι β := ⟨blockProj blk, sum_blockProj_sq blk⟩

/-- **THEOREM** (a pinching produces at most the label's information).
`S(P ρ) − S(ρ) ≤ H(p)`, `p` the block distribution of `ρ`. -/
theorem vonNeumann_pinch_sub_le (blk : ι → β) (ρ : DensityMatrix ι) :
    vonNeumannEntropy (pinchDensity blk ρ) - vonNeumannEntropy ρ ≤
      shannonEntropy (blockDist blk ρ) := by
  have h1 : pinchDensity blk ρ = krausDensity (pinchKraus blk) ρ := densityMatrix_ext <| by
    rw [pinchDensity_mat, pinch]
    exact Finset.sum_congr rfl fun b _ => by rw [pinchKraus, blockProj_conjTranspose]
  have h2 : blockDist blk ρ = krausDist (pinchKraus blk) ρ := by
    ext b
    rw [blockDist_prob]
    change _ = ((blockProj blk b * ρ.mat * (blockProj blk b)ᴴ).trace).re
    rw [blockProj_conjTranspose, Matrix.trace_mul_comm (blockProj blk b * ρ.mat), ← Matrix.mul_assoc,
      blockProj_mul_same]
  rw [h1, h2]
  exact vonNeumann_kraus_sub_le _ _

/-- **THEOREM** (in bits). The quantum history's count advances at step `k` by at most the label
information of the pinching there, in bits. -/
theorem QuantumHistory.entropyCount_step_le (H : QuantumHistory ι β) (k : ℕ) :
    H.entropyCount.elapsed k (k + 1) ≤ Landauer.shannonEntropyBits (blockDist (H.blk k) (H.pre k)) := by
  rw [H.entropyCount_step]
  exact div_le_div_of_nonneg_right (vonNeumann_pinch_sub_le _ _) (Real.log_pos one_lt_two).le

end Bound

/-! ## On the torus -/

section Torus

open PrimeDuality TimeInfiniteD

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem modePhase_unitary (κ : ι → Nat.Primes →₀ ℤ) (x : PrimeTorus) :
    (diagonal (modePhase κ x))ᴴ * diagonal (modePhase κ x) = 1 := by
  rw [diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]
  congr 1; ext i
  simp only [Pi.star_apply, modePhase, RCLike.star_def]
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Circle.norm_coe]
  simp

/-- **THEOREM** (the torus instance). Couple a state `ρ` to the prime whole through characters
`κ` and collapse onto the cut `s`. The collapsed state is the label pinching of `ρ` conjugated by
the retained phases; its entropy exceeds `S(ρ)` by at most the label information
`labelInfo s κ`, the information the collapse adds to the record. -/
theorem torus_collapse_entropy_le (s : Finset Nat.Primes) (κ : ι → Nat.Primes →₀ ℤ)
    (ρ : DensityMatrix ι) (x : PrimeTorus) :
    Matrix.of (fun i j => collapse s (fun y => coupledModes κ y ρ.mat i j) x) =
        (unitaryConjDensity (modePhase_unitary κ x) (pinchDensity (labelBlock s κ) ρ)).mat ∧
      vonNeumannEntropy (unitaryConjDensity (modePhase_unitary κ x)
          (pinchDensity (labelBlock s κ) ρ)) - vonNeumannEntropy ρ ≤
        labelInfo s κ (diagDist ρ) := by
  refine ⟨?_, ?_⟩
  · rw [collapse_coupledModes]
    rfl
  · rw [vonNeumann_unitaryConj, labelInfo, labelDist, ← blockDist_eq_pushDist]
    exact vonNeumann_pinch_sub_le _ _

end Torus

/-! ## The quantum history's Clausius relation, proved -/

section Clausius

variable {ι β R : Type*} [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β] [Fintype R]
  [DecidableEq R]

/-- A quantum history whose pinching labels enter a record (`RecordHistory`) of capacity `|R|`:
the label arriving at step `k` is the block distribution of the state before the pinching. -/
structure RecordedQuantumHistory (bath : ThermalBath) (ι β R : Type*) [Fintype ι] [DecidableEq ι]
    [Fintype β] [DecidableEq β] [Fintype R] [DecidableEq R] where
  /-- The quantum history. -/
  hist : QuantumHistory ι β
  /-- The record of its labels. -/
  record : RecordHistory bath R β
  label_eq : ∀ k, record.label k = blockDist (hist.blk k) (hist.pre k)

namespace RecordedQuantumHistory

variable {bath : ThermalBath} (Q : RecordedQuantumHistory bath ι β R)

theorem entropy_step_le (k : ℕ) :
    vonNeumannEntropy (Q.hist.state (k + 1)) - vonNeumannEntropy (Q.hist.state k) ≤
      shannonEntropy (Q.record.label k) := by
  rw [Q.label_eq, Q.hist.state_succ, ← Q.hist.entropy_pre]
  exact vonNeumann_pinch_sub_le _ _

theorem entropy_le_labelInfo {p q : ℕ} (hpq : p ≤ q) :
    vonNeumannEntropy (Q.hist.state q) - vonNeumannEntropy (Q.hist.state p) ≤
      Q.record.labelInfo p q := by
  induction q, hpq using Nat.le_induction with
  | base => simp [RecordHistory.labelInfo]
  | succ q hpq ih =>
    have := Q.entropy_step_le q
    simp only [RecordHistory.labelInfo, Finset.sum_Ico_succ_top hpq] at ih ⊢
    linarith

/-- **THEOREM** (Clausius for the quantum history, proved). Between steps `p ≤ q`, the heat
exported plus `k_B T` times the record's entropy gain is at least `k_B T` times the von Neumann
entropy produced. -/
theorem quantum_clausius {p q : ℕ} (hpq : p ≤ q) :
    bath.kT * ((vonNeumannEntropy (Q.hist.state q) - vonNeumannEntropy (Q.hist.state p)) -
      (shannonEntropy (Q.record.record q) - shannonEntropy (Q.record.record p))) ≤
      Q.record.heat p q := by
  have h1 := Q.record.heat_ge hpq
  have h2 := Q.entropy_le_labelInfo hpq
  have := bath.kT_pos
  nlinarith

/-- **THEOREM**. The heat falls short of `k_B T ΔS` by at most `k_B T ln |R|`, over any stretch. -/
theorem quantum_clausius_sub_capacity {p q : ℕ} (hpq : p ≤ q) :
    bath.kT * ((vonNeumannEntropy (Q.hist.state q) - vonNeumannEntropy (Q.hist.state p)) -
      Real.log (Fintype.card R : ℝ)) ≤ Q.record.heat p q := by
  have h := Q.quantum_clausius hpq
  have h1 := shannonEntropy_le_log_card (Q.record.record q)
  have h2 := shannonEntropy_nonneg (Q.record.record p)
  have := bath.kT_pos
  nlinarith

/-- **THEOREM** (the reversible ledger is the floor). Once the record is full at step `p`, every
later stretch exports at least the heat of the reversible ledger `quantumHeat`,
`T k_B ΔS_vN`: `δQ ≥ T dS`. -/
theorem quantum_clausius_of_full {ħ : ℝ} (hħ : 0 < ħ) {p q : ℕ} (hpq : p ≤ q)
    (hfull : shannonEntropy (Q.record.record p) = Real.log (Fintype.card R : ℝ)) :
    (Q.hist.quantumHeat bath.hk bath.hT hħ).heat q -
        (Q.hist.quantumHeat bath.hk bath.hT hħ).heat p ≤ Q.record.heat p q := by
  rw [QuantumHistory.quantumHeat_eq]
  have h := Q.quantum_clausius hpq
  have h1 := shannonEntropy_le_log_card (Q.record.record q)
  have hk : bath.T * bath.k = bath.kT := by unfold ThermalBath.kT; ring
  rw [hk]
  have := bath.kT_pos
  nlinarith

/-- **THEOREM** (the quantum heat law, as an inequality from the second law). For a quantum history
whose labels enter a record of capacity `|R|` (fresh labels):
1. each step's count is at most the label information of its pinching, in bits;
2. over every stretch, the heat is at least `k_B T ln 2 ×` (registrations `−` `log₂ |R|`);
3. from the moment the record is full, the heat is at least that of the reversible ledger
   `quantumHeat`: `δQ ≥ T dS`. -/
theorem quantum_heat_law {ħ : ℝ} (hħ : 0 < ħ) :
    (∀ k, Q.hist.entropyCount.elapsed k (k + 1) ≤
        Landauer.shannonEntropyBits (blockDist (Q.hist.blk k) (Q.hist.pre k))) ∧
      (∀ p q, p ≤ q → bath.kT * Real.log 2 *
          (Q.hist.entropyCount.elapsed p q - Real.logb 2 (Fintype.card R : ℝ)) ≤
            Q.record.heat p q) ∧
      (∀ p q, p ≤ q → shannonEntropy (Q.record.record p) = Real.log (Fintype.card R : ℝ) →
        (Q.hist.quantumHeat bath.hk bath.hT hħ).heat q -
          (Q.hist.quantumHeat bath.hk bath.hT hħ).heat p ≤ Q.record.heat p q) := by
  refine ⟨fun k => Q.hist.entropyCount_step_le k, fun p q hpq => ?_,
    fun p q hpq hfull => Q.quantum_clausius_of_full hħ hpq hfull⟩
  have h := Q.quantum_clausius_sub_capacity hpq
  rw [QuantumHistory.entropyCount_elapsed]
  have e : bath.kT * Real.log 2 *
      ((vonNeumannEntropy (Q.hist.state q) - vonNeumannEntropy (Q.hist.state p)) / Real.log 2 -
        Real.logb 2 (Fintype.card R : ℝ)) =
      bath.kT * ((vonNeumannEntropy (Q.hist.state q) - vonNeumannEntropy (Q.hist.state p)) -
        Real.log (Fintype.card R : ℝ)) := by
    rw [Real.logb]; field_simp [(Real.log_pos one_lt_two).ne']
  rw [e]; exact h

end RecordedQuantumHistory

end Clausius

end

end Unification.RegistrationCore

#print axioms Unification.RegistrationCore.specEntropy_mul_conjTranspose
#print axioms Unification.RegistrationCore.specEntropy_diagonal
#print axioms Unification.RegistrationCore.vonNeumann_pinch_id
#print axioms Unification.RegistrationCore.blockDist_eq_pushDist
#print axioms Unification.RegistrationCore.vonNeumann_pinch_sub_le
#print axioms Unification.RegistrationCore.krausBranch_mul_conjTranspose
#print axioms Unification.RegistrationCore.vonNeumann_kraus_sub_le
#print axioms Unification.RegistrationCore.QuantumHistory.entropyCount_step_le
#print axioms Unification.RegistrationCore.torus_collapse_entropy_le
#print axioms Unification.RegistrationCore.RecordedQuantumHistory.quantum_clausius
#print axioms Unification.RegistrationCore.RecordedQuantumHistory.quantum_clausius_sub_capacity
#print axioms Unification.RegistrationCore.RecordedQuantumHistory.quantum_clausius_of_full
#print axioms Unification.RegistrationCore.RecordedQuantumHistory.quantum_heat_law
