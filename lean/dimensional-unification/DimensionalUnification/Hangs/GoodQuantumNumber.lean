import Mathlib

/-!
# Two parts of one thing: only the joint quantum number is exact

A chemical bond is sorted by its orbital part, sigma or pi, with the electron's spin as a second and separate label. Near a heavy nucleus the two are
coupled, and in 2026 the bond of carbon with bismuth was measured and found not to sort in this way. Only the sum of the two is conserved.

Let `A` and `B` be quantities of two parts, such as orbit and spin, and let `H` be the Hamiltonian.

* `exchange`: if `A + B` is conserved, then what one part gains the other loses. `both_or_neither`: **so one part's quantity is conserved exactly when
  the other's is.** There is no case in which the orbit keeps its label and the spin does not.
* `keeps`: a conserved quantity keeps its value. `pure_of_alone`: **a state that is alone in its joint value stays as it is, for any coupling, however
  strong.** It is not pure because the coupling is weak. There is nothing for it to mix with.
* `label_exact_iff`: when two states of different energy share a joint value, their separate labels are exact **only at a coupling of exactly zero**.
  Any coupling at all mixes them, and there is no threshold.
* `minority_le`: the mixture is small when the coupling is small beside the difference in energy. So the separate labels are a good approximation in
  light atoms, and no more than that.
* `shares_sum`: a label is spread over the states and none of it is lost.

**The triple bond.** The orbital part along the axis is `0` (sigma) or `±1` (pi), and the spin part is `±1/2`.
* `one_alone_two_share`: the joint value `3/2` belongs to one state, and `1/2` to two.
* `pure_three_halves`: so for every Hamiltonian that conserves the joint value, the `3/2` state is pure pi.
* `half_stays`: a sigma state with spin up can mix with one state only, the pi state with spin down. `half_can_mix`: and some such Hamiltonian does
  mix them.

**Against the measurement.** Kahraman and others (Science 393, 184, 2026) find one pure pi pair, with `3/2`, and two mixed pairs, with `1/2`. In the
relativistic mean-field levels that they deposited (Zenodo 20249312), the `3/2` level is 0.9999 pi. The two `1/2` levels are 0.77 sigma with 0.23 pi,
and 0.22 sigma with 0.78 pi. So the sigma shares come to 0.99 in all.

**How this is meant.** Two parts with labels of their own is how one thing looks while the coupling between them is weak. The joint value was the
exact one all along, in light atoms too. The same holds one level up. The molecule and all that it is coupled to are again two parts, and its own
joint value is exact only as far as nothing disturbs its axis. This is a reading, and nothing here depends on it.

**What is known already.** All of the physics. That the coupling of spin and orbit leaves only the sum conserved is textbook, and it was expected for
such bonds long before it was measured. **What is taken.** That the joint value is conserved, which is the symmetry about the axis. One sigma and two
pi orbitals. Every entry of the Hamiltonian. **Not shown.** How large the coupling or the mixture is. The three measured energies do not settle it.
The state of all the electrons together, that states come in pairs of opposite sign, or that the coupling comes from relativity. Nothing here concerns
gravity.
-/

namespace DimensionalUnification.GoodQuantumNumber

section General

variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E] {H A B J : Module.End K E}

/-- **THEOREM** (exchange). The sum is conserved exactly when what `H` does to one part's quantity is the opposite of what it does to the other's. -/
theorem exchange : Commute H (A + B) ↔ H * A - A * H = -(H * B - B * H) := by
  rw [commute_iff_eq, mul_add, add_mul, ← sub_eq_zero, ← sub_eq_zero (b := -(H * B - B * H))]
  exact Eq.congr_left (by abel)

/-- **THEOREM** (both or neither). Let the sum be conserved. One part's quantity is conserved exactly when the other's is. -/
theorem both_or_neither (h : Commute H (A + B)) : Commute H A ↔ Commute H B :=
  ⟨fun a => by simpa using h.sub_right a, fun b => by simpa using h.sub_right b⟩

/-- A conserved quantity keeps its value. -/
theorem keeps (h : Commute H J) {t : K} {v : E} (hv : J v = t • v) : J (H v) = t • H v := by
  rw [← mul_apply_eq_comp, ← h.eq, mul_apply_eq_comp, hv, map_smul]

/-- **THEOREM** (alone in its joint value). If every state with the joint value `t` is a multiple of `v`, then `v` is stationary for every `H` that
conserves the joint value. -/
theorem pure_of_alone (h : Commute H J) {t : K} {v : E} (hv : J v = t • v) (alone : ∀ w, J w = t • w → ∃ c : K, w = c • v) :
    ∃ c : K, H v = c • v := alone _ (keeps h hv)

end General

section Two

variable {a b e : ℝ} {h x y : ℂ}

/-- `x` and `y` are the amplitudes of a stationary state in two states of energies `a` and `b`, coupled by `h`. -/
def Stationary (a b e : ℝ) (h x y : ℂ) : Prop := a * x + h * y = e * x ∧ star h * x + b * y = e * y

/-- The difference in energy times the product of the amplitudes is the coupling times the difference of the shares. -/
theorem Stationary.balance (s : Stationary a b e h x y) : ((a - b : ℝ) : ℂ) * (x * star y) = h * ((‖x‖ ^ 2 - ‖y‖ ^ 2 : ℝ) : ℂ) := by
  have h2 := congrArg star s.2
  simp only [star_add, star_mul', Complex.star_def, Complex.conj_conj, Complex.conj_ofReal] at h2
  have hx : x * (starRingEnd ℂ) x = ((‖x‖ ^ 2 : ℝ) : ℂ) := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hy : y * (starRingEnd ℂ) y = ((‖y‖ ^ 2 : ℝ) : ℂ) := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [Complex.ofReal_sub, Complex.ofReal_sub, ← hx, ← hy, Complex.star_def]
  linear_combination (starRingEnd ℂ) y * s.1 - x * h2

/-- **THEOREM** (no threshold). Take a stationary state of two states with different energies. It is purely one of the two exactly when the coupling
is zero. -/
theorem label_exact_iff (s : Stationary a b e h x y) (hab : a ≠ b) (hne : x ≠ 0 ∨ y ≠ 0) : x = 0 ∨ y = 0 ↔ h = 0 := by
  constructor
  · rintro (rfl | rfl)
    · simpa [hne.resolve_left (by simp)] using s.1
    · simpa [hne.resolve_right (by simp)] using s.2
  · rintro rfl
    have := s.balance
    rw [zero_mul, mul_eq_zero, mul_eq_zero, star_eq_zero, Complex.ofReal_eq_zero, sub_eq_zero] at this
    exact this.resolve_left hab

/-- **THEOREM** (a good approximation while the coupling is weak). The smaller share is at most twice the square of the coupling over the difference
in energy. -/
theorem minority_le (s : Stationary a b e h x y) (hab : a ≠ b) (one : ‖x‖ ^ 2 + ‖y‖ ^ 2 = 1) (le : ‖y‖ ^ 2 ≤ ‖x‖ ^ 2) :
    ‖y‖ ^ 2 ≤ 2 * ‖h‖ ^ 2 / (a - b) ^ 2 := by
  have k := congrArg (fun z : ℂ => ‖z‖ ^ 2) s.balance
  simp only [norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs] at k
  have pos : 0 < (a - b) ^ 2 := by have := sub_ne_zero.mpr hab; positivity
  rw [le_div_iff₀ pos]
  have d : (‖x‖ ^ 2 - ‖y‖ ^ 2) ^ 2 ≤ 1 := by nlinarith [sq_nonneg ‖x‖, sq_nonneg ‖y‖]
  have u : ‖h‖ ^ 2 * (‖x‖ ^ 2 - ‖y‖ ^ 2) ^ 2 ≤ ‖h‖ ^ 2 := mul_le_of_le_one_right (sq_nonneg _) d
  have w : 0 ≤ (a - b) ^ 2 * ‖y‖ ^ 2 * (2 * ‖x‖ ^ 2 - 1) := mul_nonneg (by positivity) (by linarith)
  nlinarith

/-- **THEOREM** (none of a label is lost). The shares of one state in all the states of an orthonormal basis come to one. -/
theorem shares_sum {ι F : Type*} [Fintype ι] [NormedAddCommGroup F] [InnerProductSpace ℂ F] (b : OrthonormalBasis ι ℂ F) {v : F} (hv : ‖v‖ = 1) :
    ∑ i, ‖inner ℂ (b i) v‖ ^ 2 = 1 := by rw [b.sum_sq_norm_inner_right, hv, one_pow]

end Two

section Bond

/-- An orbital part `-1, 0, 1` and a spin part, down or up. -/
abbrev Spinor := Fin 3 × Fin 2

/-- Twice the joint value: twice the orbital part and twice the spin part. -/
def twice (s : Spinor) : ℤ := 2 * ((s.1 : ℤ) - 1) + (2 * (s.2 : ℤ) - 1)

/-- Sigma with spin up. -/
abbrev sigmaUp : Spinor := (1, 1)
/-- Pi, of orbital part `1`, with spin down. -/
abbrev piDown : Spinor := (2, 0)
/-- Pi, of orbital part `1`, with spin up. -/
abbrev piUp : Spinor := (2, 1)

/-- Twice the joint value, as an operator. -/
def joint : Module.End ℂ (Spinor → ℂ) where
  toFun v s := twice s * v s
  map_add' v w := by ext s; simp [mul_add]
  map_smul' c v := by ext s; simp [mul_left_comm]

/-- **THEOREM** (one alone, two that share). The joint value `3/2` belongs to one state, and `1/2` to two. -/
theorem one_alone_two_share : (∀ s, twice s = 3 ↔ s = piUp) ∧ ∀ s, twice s = 1 ↔ s = sigmaUp ∨ s = piDown := by decide

theorem joint_single (s : Spinor) : joint (Pi.single s 1) = (twice s : ℂ) • Pi.single s 1 := by
  ext r
  by_cases hr : r = s <;> simp [joint, hr]

theorem zero_of_ne {w : Spinor → ℂ} {t : ℤ} (hw : joint w = (t : ℂ) • w) {s : Spinor} (hs : twice s ≠ t) : w s = 0 := by
  have := congrFun hw s
  simp only [joint, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul] at this
  exact (mul_eq_mul_right_iff.mp this).resolve_left (by exact_mod_cast hs)

/-- **THEOREM** (the pure pair). Every Hamiltonian that conserves the joint value leaves the `3/2` state purely pi. -/
theorem pure_three_halves {H : Module.End ℂ (Spinor → ℂ)} (h : Commute H joint) : ∃ c : ℂ, H (Pi.single piUp 1) = c • Pi.single piUp 1 :=
  pure_of_alone h (joint_single piUp) fun w hw => ⟨w piUp, by
    ext r
    by_cases hr : r = piUp
    · simp [hr]
    · simp [hr, zero_of_ne hw fun h3 => hr ((one_alone_two_share.1 r).mp (h3.trans (by decide)))]⟩

/-- **THEOREM** (the mixed pairs). Sigma with spin up can go into itself and into pi with spin down, and into nothing else. -/
theorem half_stays {H : Module.End ℂ (Spinor → ℂ)} (h : Commute H joint) {s : Spinor} (h1 : s ≠ sigmaUp) (h2 : s ≠ piDown) :
    H (Pi.single sigmaUp 1) s = 0 :=
  zero_of_ne (keeps h (joint_single sigmaUp)) fun k => ((one_alone_two_share.2 s).mp (k.trans (by decide))).elim h1 h2

/-- **THEOREM** (they can mix). Some Hamiltonian that conserves the joint value takes the one into the other. -/
theorem half_can_mix : ∃ H : Module.End ℂ (Spinor → ℂ), Commute H joint ∧ H (Pi.single sigmaUp 1) = Pi.single piDown 1 := by
  have k : ∀ s, twice (Equiv.swap sigmaUp piDown s) = twice s := by decide
  have q : ∀ s, Equiv.swap sigmaUp piDown s = sigmaUp ↔ s = piDown := by decide
  refine ⟨LinearMap.funLeft ℂ ℂ (Equiv.swap sigmaUp piDown), LinearMap.ext fun v => funext fun s => ?_, funext fun s => ?_⟩
  · simp only [mul_apply_eq_comp, LinearMap.funLeft_apply, joint, LinearMap.coe_mk, AddHom.coe_mk, k]
  · simp only [LinearMap.funLeft_apply, Pi.single_apply, q]

end Bond

end DimensionalUnification.GoodQuantumNumber

#print axioms DimensionalUnification.GoodQuantumNumber.exchange
#print axioms DimensionalUnification.GoodQuantumNumber.both_or_neither
#print axioms DimensionalUnification.GoodQuantumNumber.pure_of_alone
#print axioms DimensionalUnification.GoodQuantumNumber.label_exact_iff
#print axioms DimensionalUnification.GoodQuantumNumber.minority_le
#print axioms DimensionalUnification.GoodQuantumNumber.shares_sum
#print axioms DimensionalUnification.GoodQuantumNumber.one_alone_two_share
#print axioms DimensionalUnification.GoodQuantumNumber.pure_three_halves
#print axioms DimensionalUnification.GoodQuantumNumber.half_stays
#print axioms DimensionalUnification.GoodQuantumNumber.half_can_mix
