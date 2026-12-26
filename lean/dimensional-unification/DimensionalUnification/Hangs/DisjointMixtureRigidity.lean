import DimensionalUnification.Hangs.BostConnesPhase
import DimensionalUnification.Hangs.PrimeMixtures

/-!
# Rigidity of disjoint-support weighted prime mixtures

Resolves the open question noted in `PrimeMixtures.lean`: while three *attenuated* weighted
mixtures with disjoint prime supports can accidentally share a complex value with modulus `< 1`,
three disjoint-support positive-weight prime mixtures can **never** simultaneously reach unit
coherence at a common phase for any `t ≠ 0`.

1. **Rotated unit-signal real part bound (`re_signal_mul_exp_le_one`):**
   for any `p, t, θ`, `(signal p t * exp (-(θ : ℂ) * I)).re ≤ 1`.
2. **Phase-equality characterization (`re_signal_mul_exp_eq_one_iff`):**
   `(signal p t * exp (-(θ : ℂ) * I)).re = 1 ↔ signal p t = exp ((θ : ℂ) * I)`.
3. **Coherent mixture forces every member phase (`coherent_weighted_signal_forces_member_phase`):**
   if positive weights summing to `1` achieve real part `1` at phase `θ`, every prime in the
   support sits at exactly `exp ((θ : ℂ) * I)`.
4. **No coherent triple with disjoint supports (`coherent_triple_disjoint_impossible`):**
   three nonempty, pairwise disjoint prime-supported positive-weight mixtures cannot all reach
   unit coherence at the same phase `θ` at any `t ≠ 0`.
5. **Strict attenuation off coherence (`noncoherent_modulus_strict_attenuation`):**
   if at least one member of the support deviates from `exp ((θ : ℂ) * I)`, the rotated real
   part of the weighted mixture is strictly less than `1`.

**What is taken.** Prime-frequency signals `signal p t = exp (-i t log p)` from `PrimePairs`.

**What is not shown.** Bounding the supremum of `|S_A(t)|` over *attenuated* accidental triple
coincidences `S_A(t) = S_B(t) = S_C(t)` with `|S_A(t)| < 1` (explored numerically in
`rust/prime-holder-rigidity/src/disjoint_mixture_beats.rs`).
-/

namespace DimensionalUnification.Hangs.DisjointMixtureRigidity

open Complex Finset DimensionalUnification.PrimePairs

/-- Positive-weight linear combination of prime signals over support `S`. -/
noncomputable def weightedSignal (S : Finset ℕ) (w : ℕ → ℝ) (t : ℝ) : ℂ :=
  ∑ p ∈ S, (w p : ℂ) * signal p t

private lemma rotated_signal_eq (p : ℕ) (t θ : ℝ) :
    signal p t * exp (-(θ : ℂ) * I) = exp (((-(t * Real.log p + θ) : ℝ) : ℂ) * I) := by
  unfold signal
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- **Rotating any prime signal by any phase `θ` yields real part at most `1`.** -/
theorem re_signal_mul_exp_le_one (p : ℕ) (t θ : ℝ) :
    (signal p t * exp (-(θ : ℂ) * I)).re ≤ 1 := by
  rw [rotated_signal_eq, Complex.exp_ofReal_mul_I_re]
  exact Real.cos_le_one _

/-- **A rotated prime signal hits real part `1` iff it equals `exp (i θ)` exactly.** -/
theorem re_signal_mul_exp_eq_one_iff (p : ℕ) (t θ : ℝ) :
    (signal p t * exp (-(θ : ℂ) * I)).re = 1 ↔ signal p t = exp ((θ : ℂ) * I) := by
  constructor
  · intro hre
    set z : ℂ := signal p t * exp (-(θ : ℂ) * I)
    have htrig : z.re ^ 2 + z.im ^ 2 = 1 := by
      have hz : z = exp (((-(t * Real.log p + θ) : ℝ) : ℂ) * I) := rotated_signal_eq p t θ
      rw [hz, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
      exact Real.cos_sq_add_sin_sq _
    have him : z.im = 0 := by nlinarith
    have hz1 : z = 1 := Complex.ext hre him
    have := congrArg (fun u : ℂ => u * exp ((θ : ℂ) * I)) hz1
    simpa [z, mul_assoc, ← Complex.exp_add] using this
  · intro h
    rw [h, ← Complex.exp_add]
    simp

private lemma re_weighted_rotated_eq (S : Finset ℕ) (w : ℕ → ℝ) (t θ : ℝ) :
    (weightedSignal S w t * exp (-(θ : ℂ) * I)).re =
      ∑ p ∈ S, w p * (signal p t * exp (-(θ : ℂ) * I)).re := by
  unfold weightedSignal
  rw [Finset.sum_mul, Complex.re_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [mul_assoc, Complex.mul_re]
  simp

private lemma re_weighted_rotated_le_one {S : Finset ℕ} {w : ℕ → ℝ} {t θ : ℝ}
    (hw : ∀ p ∈ S, 0 < w p) (hsum : ∑ p ∈ S, w p = 1) :
    (weightedSignal S w t * exp (-(θ : ℂ) * I)).re ≤ 1 := by
  rw [re_weighted_rotated_eq, ← hsum]
  refine Finset.sum_le_sum fun p hp => ?_
  have hle : (signal p t * exp (-(θ : ℂ) * I)).re ≤ 1 := re_signal_mul_exp_le_one p t θ
  nlinarith [hw p hp]

/-- **Unit coherence of a convex prime mixture forces every member prime to sit at phase `θ`.** -/
theorem coherent_weighted_signal_forces_member_phase {S : Finset ℕ} {w : ℕ → ℝ} {t θ : ℝ}
    (hw : ∀ p ∈ S, 0 < w p) (hsum : ∑ p ∈ S, w p = 1)
    (hcoh : (weightedSignal S w t * exp (-(θ : ℂ) * I)).re = 1) :
    ∀ p ∈ S, signal p t = exp ((θ : ℂ) * I) := by
  have hgap_zero :
      ∑ p ∈ S, w p * (1 - (signal p t * exp (-(θ : ℂ) * I)).re) = 0 := by
    have h1 :
        ∑ p ∈ S, w p * (1 - (signal p t * exp (-(θ : ℂ) * I)).re) =
          (∑ p ∈ S, w p) - ∑ p ∈ S, w p * (signal p t * exp (-(θ : ℂ) * I)).re := by
      simp_rw [mul_sub, mul_one]
      exact Finset.sum_sub_distrib _ _
    rw [h1, hsum, ← re_weighted_rotated_eq, hcoh, sub_self]
  have hnn : ∀ p ∈ S, 0 ≤ w p * (1 - (signal p t * exp (-(θ : ℂ) * I)).re) := by
    intro p hp
    exact mul_nonneg (hw p hp).le (sub_nonneg.mpr (re_signal_mul_exp_le_one p t θ))
  intro p hp
  have hterm : w p * (1 - (signal p t * exp (-(θ : ℂ) * I)).re) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hgap_zero p hp
  have hre_eq : (signal p t * exp (-(θ : ℂ) * I)).re = 1 := by
    have hsub : 1 - (signal p t * exp (-(θ : ℂ) * I)).re = 0 :=
      (mul_eq_zero.mp hterm).resolve_left (hw p hp).ne'
    linarith
  exact (re_signal_mul_exp_eq_one_iff p t θ).mp hre_eq

/-- **Three nonempty, pairwise disjoint prime-supported mixtures cannot all hit unit coherence at a shared phase for `t ≠ 0`.** -/
theorem coherent_triple_disjoint_impossible
    {A B C : Finset ℕ} {wA wB wC : ℕ → ℝ} {t θ : ℝ}
    (ht : t ≠ 0)
    (hAp : ∀ p ∈ A, p.Prime) (hBp : ∀ p ∈ B, p.Prime) (hCp : ∀ p ∈ C, p.Prime)
    (hAne : A.Nonempty) (hBne : B.Nonempty) (hCne : C.Nonempty)
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (hwA : ∀ p ∈ A, 0 < wA p) (hsumA : ∑ p ∈ A, wA p = 1)
    (hwB : ∀ p ∈ B, 0 < wB p) (hsumB : ∑ p ∈ B, wB p = 1)
    (hwC : ∀ p ∈ C, 0 < wC p) (hsumC : ∑ p ∈ C, wC p = 1)
    (hcohA : (weightedSignal A wA t * exp (-(θ : ℂ) * I)).re = 1)
    (hcohB : (weightedSignal B wB t * exp (-(θ : ℂ) * I)).re = 1)
    (hcohC : (weightedSignal C wC t * exp (-(θ : ℂ) * I)).re = 1) :
    False := by
  obtain ⟨p, hp⟩ := hAne
  obtain ⟨q, hq⟩ := hBne
  obtain ⟨r, hr⟩ := hCne
  have hpq : p ≠ q := fun h => Finset.disjoint_left.mp hAB hp (h ▸ hq)
  have hpr : p ≠ r := fun h => Finset.disjoint_left.mp hAC hp (h ▸ hr)
  have hqr : q ≠ r := fun h => Finset.disjoint_left.mp hBC hq (h ▸ hr)
  have hsA : signal p t = exp ((θ : ℂ) * I) :=
    coherent_weighted_signal_forces_member_phase hwA hsumA hcohA p hp
  have hsB : signal q t = exp ((θ : ℂ) * I) :=
    coherent_weighted_signal_forces_member_phase hwB hsumB hcohB q hq
  have hsC : signal r t = exp ((θ : ℂ) * I) :=
    coherent_weighted_signal_forces_member_phase hwC hsumC hcohC r hr
  exact no_triple_aligns (hAp p hp) (hBp q hq) (hCp r hr) hpq hpr hqr ht
    ⟨hsA.trans hsB.symm, hsA.trans hsC.symm⟩

/-- **If any prime in a convex mixture sits off phase `θ`, the rotated real part is strictly below `1`.** -/
theorem noncoherent_modulus_strict_attenuation {S : Finset ℕ} {w : ℕ → ℝ} {t θ : ℝ}
    (hw : ∀ p ∈ S, 0 < w p) (hsum : ∑ p ∈ S, w p = 1)
    (h_not_all : ∃ p ∈ S, signal p t ≠ exp ((θ : ℂ) * I)) :
    (weightedSignal S w t * exp (-(θ : ℂ) * I)).re < 1 := by
  refine lt_of_le_of_ne (re_weighted_rotated_le_one hw hsum) fun heq => ?_
  obtain ⟨p, hp, hne⟩ := h_not_all
  exact hne (coherent_weighted_signal_forces_member_phase hw hsum heq p hp)

end DimensionalUnification.Hangs.DisjointMixtureRigidity

#print axioms DimensionalUnification.Hangs.DisjointMixtureRigidity.re_signal_mul_exp_le_one
#print axioms DimensionalUnification.Hangs.DisjointMixtureRigidity.re_signal_mul_exp_eq_one_iff
#print axioms DimensionalUnification.Hangs.DisjointMixtureRigidity.coherent_weighted_signal_forces_member_phase
#print axioms DimensionalUnification.Hangs.DisjointMixtureRigidity.coherent_triple_disjoint_impossible
#print axioms DimensionalUnification.Hangs.DisjointMixtureRigidity.noncoherent_modulus_strict_attenuation
