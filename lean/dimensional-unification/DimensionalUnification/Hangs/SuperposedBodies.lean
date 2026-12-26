import DimensionalUnification.Hangs.HorizonDecoherence
import DimensionalUnification.Hangs.Mutual

/-!
# Two massive bodies, each in a superposition of two places

What does gravity do for a body in a superposition of two places? Three answers are defended. It follows the superposition, so each branch has its
own field. It follows the mean, so there is one field for both: this is semiclassical gravity. Or it reduces the state, and then the body is in one
place. The core has one smooth geometry and does not say. `HorizonDecoherence` needs the first: if both branches act on a horizon alike, the body
does not decohere.

**The input.** Gravity between two bodies held in place is a linear map of the one wave, and it is diagonal in their positions. That is
`Interaction`. There may be an unseen environment. The core does not have this as a theorem: it has no interaction of its own. This file says what
goes with the input.

`fringe a b b'` is the interference term of the second body between the places `b` and `b'`, with the first body at the one place `a`: how far its
fringes are shifted, and their visibility.
* `follows_wave`: a linear map follows the superposition. Each pair of places evolves as if the bodies were there and nowhere else.
* `mean_field_is_blind`: if two bodies that start in a product state are left in one, the fringes of one do not depend on where the other is.
  `blind_of_meanField`: so it is for a linear map that agrees with the mean field on even one wave. The mean-field rule itself is not linear, so in
  general it is outside `Interaction`. This says that they agree only where the fringes are blind.
* `entangled_iff`: **if no which-path information is left in the environment, two bodies are left entangled exactly when the fringes of one depend
  on where the other is.** For that the other need only be in one place at a time, so it can be measured with one body in superposition and not two.
* `entangles_of_decoheres`: **decoherence by a horizon, and entanglement of a pair, ask the same of the field.** If the fields of the two branches
  of a body differ enough for a horizon to decohere it, they differ enough to entangle the body with a second one, for any short enough time, at
  some two places.
* `newton_entangles`, `concurrence_eq`: for Newton's potential, with the size. For the masses, distances and time of Bose and others
  (arXiv:1707.06050) it is about `0.16` of the most.
* `exchange_is_controlledPhase`, `exchange_entangles`: the exchange between two prime modes that `Mutual` puts in is of this kind, a controlled
  phase, and it entangles them.

**A test.** Let two bodies be held so, with gravity alone between them, and let nothing else learn where they are. If they are not entangled, though
the fringes of each are known to depend on where the other is, then the input is false, and `HorizonDecoherence` has no ground to stand on. If
coherence is lost that nothing else can account for, then gravity reduces the state with no horizon there, which the programme denies.

**What is known already.** The argument from linearity is Feynman's (1957). That the fringes of one body are enough: Plávala (arXiv:2508.03052).
That decoherence by a horizon goes with entanglement: Belenchia and others (arXiv:1807.07015), Danielson, Satishchandran and Wald
(arXiv:2112.10798). Ordinary quantum gravity says the same, so this test does not single the programme out.

**What is taken.** Quantum mechanics, as in the core, and the input above. In `entangles_of_decoheres`: that decoherence goes by the difference of
the two fields, which is how `fieldDifference` is defined; that the field at a point does not depend on what is there to feel it; that a uniform
potential has no effect. In `newton_entangles`, Newton's law for bodies that are each in one place.

**What is not shown.** That gravity is such a map. What the geometry is when a body is in superposition: the core has one metric, matched to a mean
energy for a small change of a view, and here it would have to be read as the metric that goes with one branch. That the two places in
`entangles_of_decoheres` are ones where a body can be held. That no which-path information is left is a hypothesis.
-/

namespace DimensionalUnification.SuperposedBodies

open MeasureTheory
open DimensionalUnification.HorizonDecoherence
open scoped ENNReal ComplexConjugate

noncomputable section

/-! ## The interaction of a pair -/

/-- An interaction of two bodies that is diagonal in their positions. `A` and `B` are the places of the first and the second. -/
structure Interaction (A B H : Type*) [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  /-- The change is linear. `H` is the unseen side. -/
  change : (A × B → ℂ) →ₗ[ℂ] (A × B → H)
  /-- Bodies held at two places stay there. -/
  held : ∀ x y, y ≠ x → change (Pi.single x 1) y = 0
  /-- Nothing is lost. -/
  one : ∀ x, ‖change (Pi.single x 1) x‖ = 1

variable {A B H : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- A product state: each body has a wave of its own. -/
def both (f : A → ℂ) (g : B → ℂ) : A × B → ℂ := fun x => f x.1 * g x.2

/-- The state after the interaction is a product. -/
def IsProduct (φ : A × B → H) : Prop := ∃ (f : A → ℂ) (g : B → H), ∀ a b, φ (a, b) = f a • g b

omit [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] in
theorem isProduct_both (p : A → ℂ) (q : B → ℂ) : IsProduct (both p q) := ⟨p, q, fun _ _ => rfl⟩

namespace Interaction

variable (P : Interaction A B H)

/-- The state of the environment when the bodies are at the places `x`. -/
def beside (x : A × B) : H := P.change (Pi.single x 1) x

/-- The interference term of the second body between `b` and `b'`, with the first at `a`. -/
def fringe (a : A) (b b' : B) : ℂ := inner ℂ (P.beside (a, b)) (P.beside (a, b'))

/-- No which-path information: no two pairs of places can be distinguished in the environment. -/
def NoWhichPath : Prop := ∀ x y, ‖inner ℂ (P.beside x) (P.beside y)‖ = 1

/-- **THEOREM** (a linear map follows the superposition). Whatever the amplitudes, each pair of places evolves as it does when the bodies are there
and nowhere else. -/
theorem follows_wave (ψ : A × B → ℂ) (x : A × B) : P.change ψ x = ψ x • P.beside x := by
  have h : ψ = ∑ y, ψ y • Pi.single y (1 : ℂ) := by ext z; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [h]
  rw [map_sum, Finset.sum_apply, Finset.sum_eq_single x]
  · rw [map_smul, Pi.smul_apply]; rfl
  · intro y _ hy
    rw [map_smul, Pi.smul_apply, P.held y x hy.symm, smul_zero]
  · simp

variable {P} {f : A → ℂ} {g : B → ℂ}

/-- **THEOREM** (the mean field is blind). If bodies that start in a product state are left in one, the fringes of the second do not depend on where
the first is. -/
theorem mean_field_is_blind (hf : ∀ a, f a ≠ 0) (hg : ∀ b, g b ≠ 0) (h : IsProduct (P.change (both f g))) (a a' : A) (b b' : B) :
    P.fringe a b b' = P.fringe a' b b' := by
  obtain ⟨p, q, e⟩ := h
  have k : ∀ a b, P.beside (a, b) = (p a / f a) • (g b)⁻¹ • q b := fun a b => by
    have := e a b
    rw [follows_wave, both] at this
    have c : (f a)⁻¹ * (g b)⁻¹ * (f a * g b) = 1 := by have := hf a; have := hg b; field_simp
    rw [div_eq_mul_inv, mul_comm, mul_smul, smul_comm (p a), ← this, smul_smul, smul_smul]
    simp only [c, one_smul]
  have n : ∀ a, ‖p a / f a‖ * ‖(g b)⁻¹ • q b‖ = 1 := fun a => by rw [← norm_smul, ← k]; exact P.one _
  have s : ‖p a / f a‖ = ‖p a' / f a'‖ := mul_right_cancel₀ (right_ne_zero_of_mul_eq_one (n a)) ((n a).trans (n a').symm)
  have t : ∀ a, P.fringe a b b' = (‖p a / f a‖ : ℂ) ^ 2 * inner ℂ ((g b)⁻¹ • q b) ((g b')⁻¹ • q b') := fun a => by
    rw [fringe, k, k, inner_smul_left, inner_smul_right, ← mul_assoc, Complex.conj_mul']
  rw [t, t, s]

/-- The mean field. `θ a b` is the phase when the bodies are at `a` and at `b`. Each body gets the mean phase over the probabilities of the other.
-/
def meanField (θ : A → B → ℝ) (f : A → ℂ) (g : B → ℂ) : A × B → ℂ :=
  both (fun a => f a * Complex.exp ((∑ b, ‖g b‖ ^ 2 * θ a b : ℝ) * Complex.I)) fun b => g b * Complex.exp ((∑ a, ‖f a‖ ^ 2 * θ a b : ℝ) * Complex.I)
/-- **THEOREM** (a linear map that agrees with the mean field is blind). If a linear map agrees with the mean field on one wave with a nonzero
amplitude at every place, then the fringes of the second body do not depend on where the first is, even when the first is in one place. -/
theorem blind_of_meanField {P : Interaction A B ℂ} {θ : A → B → ℝ} (hf : ∀ a, f a ≠ 0) (hg : ∀ b, g b ≠ 0) (h : P.change (both f g) = meanField θ f g)
    (a a' : A) (b b' : B) : P.fringe a b b' = P.fringe a' b b' :=
  mean_field_is_blind hf hg (h ▸ isProduct_both _ _) a a' b b'

/-- With no which-path information, each pair of places gets a phase, and that is all. -/
theorem phase_of_noWhichPath (h : P.NoWhichPath) (x₀ : A × B) : ∃ u : A × B → ℂ, (∀ x, conj (u x) * u x = 1) ∧ ∀ x,
    P.beside x = u x • P.beside x₀ := by
  have n : ∀ x, ‖P.beside x‖ = 1 := P.one
  have k : ∀ x, ∃ u : ℂ, P.beside x = u • P.beside x₀ := fun x => by
    have z : ∀ x, P.beside x ≠ 0 := fun x hx => by simpa [hx] using n x
    obtain ⟨u, -, hu⟩ := (norm_inner_eq_norm_iff (𝕜 := ℂ) (z x₀) (z x)).1 (by rw [h, n, n, one_mul])
    exact ⟨u, hu⟩
  choose u hu using k
  refine ⟨u, fun x => ?_, hu⟩
  have := n x
  rw [hu, norm_smul, n, mul_one] at this
  rw [Complex.conj_mul', this]; simp

/-- **THEOREM** (what leaves a product state). Let there be no which-path information. Bodies that start in a product state, with a nonzero
amplitude at every place, are left in one exactly when the fringes of the second do not depend on where the first is. -/
theorem isProduct_iff (h : P.NoWhichPath) (hf : ∀ a, f a ≠ 0) (hg : ∀ b, g b ≠ 0) :
    IsProduct (P.change (both f g)) ↔ ∀ a a' b b', P.fringe a b b' = P.fringe a' b b' := by
  refine ⟨mean_field_is_blind hf hg, fun k => ?_⟩
  rcases isEmpty_or_nonempty (A × B) with e | ⟨⟨a₀, b₀⟩⟩
  · exact ⟨0, 0, fun a b => (e.false (a, b)).elim⟩
  obtain ⟨u, hu, e⟩ := phase_of_noWhichPath h (a₀, b₀)
  refine ⟨fun a => f a * u (a, b₀) * conj (u (a₀, b₀)), fun b => (g b * u (a₀, b)) • P.beside (a₀, b₀), fun a b => ?_⟩
  have n : inner ℂ (P.beside (a₀, b₀)) (P.beside (a₀, b₀)) = (1 : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K, show ‖P.beside (a₀, b₀)‖ = 1 from P.one _]; simp
  have t : ∀ a b, P.fringe a b₀ b = conj (u (a, b₀)) * u (a, b) := fun a b => by
    rw [fringe, e (a, b₀), e (a, b), inner_smul_left, inner_smul_right, n, mul_one]
  have r := k a a₀ b₀ b
  rw [t, t] at r
  rw [follows_wave, both, e (a, b), smul_smul, smul_smul]
  congr 1
  linear_combination (-(f a * g b * u (a, b))) * hu (a, b₀) + f a * g b * u (a, b₀) * r

/-- **THEOREM** (entangled). With no which-path information, the pair is left entangled exactly when the fringes of one body depend on where the
other is. -/
theorem entangled_iff (h : P.NoWhichPath) (hf : ∀ a, f a ≠ 0) (hg : ∀ b, g b ≠ 0) :
    ¬ IsProduct (P.change (both f g)) ↔ ∃ a a' b b', P.fringe a b b' ≠ P.fringe a' b b' := by
  rw [isProduct_iff h hf hg]; push Not; rfl

end Interaction

/-! ## A controlled phase -/

/-- A controlled phase: each pair of places gets its own phase. -/
def controlledPhase (θ : A → B → ℝ) : Interaction A B ℂ where
  change := { toFun := fun ψ x => ψ x * Complex.exp (θ x.1 x.2 * Complex.I)
              map_add' := fun _ _ => funext fun _ => add_mul _ _ _
              map_smul' := fun _ _ => funext fun _ => mul_assoc _ _ _ }
  held := fun x y h => by simp [Pi.single_eq_of_ne h]
  one := fun x => by simp [Complex.norm_exp_ofReal_mul_I]

variable (θ : A → B → ℝ)
theorem controlledPhase_beside (x : A × B) : (controlledPhase θ).beside x = Complex.exp (θ x.1 x.2 * Complex.I) := by
  simp [Interaction.beside, controlledPhase]
theorem controlledPhase_noWhichPath : (controlledPhase θ).NoWhichPath := fun x y => by
  rw [controlledPhase_beside, controlledPhase_beside, RCLike.inner_apply, norm_mul, RCLike.norm_conj, Complex.norm_exp_ofReal_mul_I,
    Complex.norm_exp_ofReal_mul_I, one_mul]
theorem controlledPhase_fringe (a : A) (b b' : B) : (controlledPhase θ).fringe a b b' = Complex.exp ((θ a b' - θ a b : ℝ) * Complex.I) := by
  rw [Interaction.fringe, controlledPhase_beside, controlledPhase_beside, RCLike.inner_apply, ← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp
  ring

/-- **THEOREM** (a phase that depends on both places). If the four phases do not cancel, and what is left is less than `2π`, the pair is left
entangled. -/
theorem entangled_of_angle {a a' : A} {b b' : B} (h0 : θ a b' - θ a b - (θ a' b' - θ a' b) ≠ 0)
    (h1 : |θ a b' - θ a b - (θ a' b' - θ a' b)| < 2 * Real.pi) {f : A → ℂ} {g : B → ℂ} (hf : ∀ a, f a ≠ 0) (hg : ∀ b, g b ≠ 0) :
    ¬ IsProduct ((controlledPhase θ).change (both f g)) := by
  refine (Interaction.entangled_iff (controlledPhase_noWhichPath θ) hf hg).2 ⟨a, a', b, b', fun e => h0 ?_⟩
  rw [controlledPhase_fringe, controlledPhase_fringe] at e
  have k : Complex.exp ((θ a b' - θ a b - (θ a' b' - θ a' b) : ℝ) * Complex.I) = 1 := by
    rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub, e, div_self (Complex.exp_ne_zero _)]
  have c := congrArg Complex.re k
  rw [Complex.exp_ofReal_mul_I_re, Complex.one_re] at c
  exact (Real.cos_eq_one_iff_of_lt_of_lt (abs_lt.1 h1).1 (abs_lt.1 h1).2).1 c

/-! ## A horizon, and a pair -/

/-- The couplings of a horizon to the two branches, `e` and `e'`. Only the difference decoheres. -/
def fieldDifference (μ : Measure ℝ) (e e' : ℝ) : Measure ℝ := ENNReal.ofReal ((e - e') ^ 2) • μ
theorem decoherence_fieldDifference (μ : Measure ℝ) (e e' T : ℝ) : decoherence (fieldDifference μ e e') T = ENNReal.ofReal
    ((e - e') ^ 2) * decoherence μ T := by
  rw [decoherence, fieldDifference, lintegral_smul_measure, smul_eq_mul, decoherence]

/-- **THEOREM** (the mean field does not decohere). If both branches act on it alike, a horizon never decoheres them. -/
theorem mean_field_no_decoherence (μ : Measure ℝ) (e T : ℝ) : decoherence (fieldDifference μ e e) T = 0 := by rw [decoherence_fieldDifference]; simp
variable {S : Type*} {L : (S → ℝ) → ℝ} {Φ : Bool → S → ℝ} {μ : Measure ℝ} {T : ℝ}

/-- If a horizon decoheres the two branches, their fields differ by more than a constant. -/
theorem differs_of_decoherence (flat : ∀ (f g : S → ℝ) (c : ℝ), (∀ y, f y = g y + c) → L f = L g)
    (h : decoherence (fieldDifference μ (L (Φ false)) (L (Φ true))) T ≠ 0) :
    ∃ y y', Φ false y' - Φ false y - (Φ true y' - Φ true y) ≠ 0 := by
  by_contra! k
  apply h
  have e : L (Φ false) = L (Φ true) := by
    rcases isEmpty_or_nonempty S with i | ⟨⟨y₀⟩⟩
    · exact flat _ _ 0 fun y => i.elim y
    · exact flat _ _ (Φ false y₀ - Φ true y₀) fun y => by linarith [k y₀ y]
  rw [e, mean_field_no_decoherence]

/-- **THEOREM** (a field that lets a horizon decohere a body can entangle a pair). A body is in a superposition of two places, `false` and `true`,
and `Φ` is its field from each. `L` is the coupling of a field to a horizon. If the horizon decoheres the two branches, there are two places at
which a second body, held for any short enough time, is entangled with the first. Its mass and the time are in `s`. -/
theorem entangles_of_decoheres (flat : ∀ (f g : S → ℝ) (c : ℝ), (∀ y, f y = g y + c) → L f = L g)
    (h : decoherence (fieldDifference μ (L (Φ false)) (L (Φ true))) T ≠ 0) :
    ∃ (y : Bool → S) (s₀ : ℝ), 0 < s₀ ∧ ∀ s, 0 < s → s < s₀ → ∀ f g : Bool → ℂ, (∀ a, f a ≠ 0) → (∀ b, g b ≠ 0) →
      ¬ IsProduct ((controlledPhase fun a b => s * Φ a (y b)).change (both f g)) := by
  obtain ⟨y, y', d⟩ := differs_of_decoherence flat h
  set D := Φ false y' - Φ false y - (Φ true y' - Φ true y) with hD
  have hd : 0 < |D| := abs_pos.2 d
  refine ⟨fun b => if b then y' else y, 2 * Real.pi / |D|, by positivity, fun s h0 h1 f g hf hg => ?_⟩
  have e : s * Φ false y' - s * Φ false y - (s * Φ true y' - s * Φ true y) = s * D := by rw [hD]; ring
  refine entangled_of_angle _ (a := false) (a' := true) (b := false) (b' := true) ?_ ?_ hf hg
  · simp only [ite_true, Bool.false_eq_true, ite_false, e]; exact mul_ne_zero h0.ne' d
  · simp only [ite_true, Bool.false_eq_true, ite_false, e]
    rw [abs_mul, abs_of_pos h0]
    exact (lt_div_iff₀ hd).1 h1

/-! ## Newton's potential -/

/-- Two bodies in a line, `d` apart, each in a superposition of its place and a second one `δ` further along. The phase is `k` over the distance,
where `k` is `G m m' t / ħ`. -/
def newton (k d δ : ℝ) (a b : Bool) : ℝ := k / (d + (if b then δ else 0) - (if a then δ else 0))

theorem newton_angle {k d δ : ℝ} (h0 : 0 < δ) (h1 : δ < d) :
    newton k d δ false true - newton k d δ false false - (newton k d δ true true - newton k d δ true false) = 2 * k * δ ^ 2 /
      (d * (d ^ 2 - δ ^ 2)) := by
  have a : d ≠ 0 := by linarith
  have b : d + δ ≠ 0 := by linarith
  have c : d - δ ≠ 0 := by linarith
  have e : d ^ 2 - δ ^ 2 ≠ 0 := by rw [sq_sub_sq]; exact mul_ne_zero b c
  simp only [newton, ite_true, Bool.false_eq_true, ite_false, add_zero, sub_zero, add_sub_cancel_right]
  field_simp
  ring

/-- **THEOREM** (Newton's potential entangles). -/
theorem newton_entangles {k d δ : ℝ} (hk : 0 < k) (h0 : 0 < δ) (h1 : δ < d) (h2 : 2 * k * δ ^ 2 / (d * (d ^ 2 - δ ^ 2)) < 2 * Real.pi)
    {f g : Bool → ℂ}
    (hf : ∀ a, f a ≠ 0) (hg : ∀ b, g b ≠ 0) : ¬ IsProduct ((controlledPhase (newton k d δ)).change (both f g)) := by
  have hd : 0 < d := h0.trans h1
  have hs : 0 < d ^ 2 - δ ^ 2 := by nlinarith
  have hp : 0 < 2 * k * δ ^ 2 / (d * (d ^ 2 - δ ^ 2)) := by positivity
  refine entangled_of_angle _ (a := false) (a' := true) (b := false) (b' := true) ?_ ?_ hf hg
  · rw [newton_angle h0 h1]; exact hp.ne'
  · rw [newton_angle h0 h1, abs_of_pos hp]; exact h2

/-- The concurrence of two bodies in two places each: from `0`, for a product state, to `1`. -/
def concurrence (φ : Bool × Bool → ℂ) : ℝ := ‖2 * (φ (false, true) * φ (true, false) - φ (false, false) * φ (true, true))‖

/-- **THEOREM** (how much). With equal amplitudes, it is the sine of half the phase that does not cancel. -/
theorem concurrence_eq (θ : Bool → Bool → ℝ) : concurrence ((controlledPhase θ).change (both (fun _ => 1 / 2) (fun _ => 1))) =
    |Real.sin ((θ false true - θ false false - (θ true true - θ true false)) / 2)| := by
  set x := θ false true - θ false false - (θ true true - θ true false) with hx
  have e : 2 * (1 / 2 * 1 * Complex.exp (θ false true * Complex.I) * (1 / 2 * 1 * Complex.exp (θ true false * Complex.I)) -
      1 / 2 * 1 * Complex.exp (θ false false * Complex.I) * (1 / 2 * 1 * Complex.exp (θ true true * Complex.I))) =
      1 / 2 * Complex.exp ((θ false false + θ true true : ℝ) * Complex.I) * (Complex.exp (Complex.I * x) - 1) := by
    have : Complex.exp (θ false true * Complex.I) * Complex.exp (θ true false * Complex.I) =
        Complex.exp ((θ false false + θ true true : ℝ) * Complex.I) * Complex.exp (Complex.I * x) := by
      rw [← Complex.exp_add, ← Complex.exp_add, hx]; congr 1; push_cast; ring
    have k : Complex.exp ((θ false false + θ true true : ℝ) * Complex.I) = Complex.exp (θ false false * Complex.I) * Complex.exp
      (θ true true * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    linear_combination (1 / 2) * this + (1 / 2) * k
  change ‖_‖ = _
  simp only [controlledPhase, both, LinearMap.coe_mk, AddHom.coe_mk]
  rw [e, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul]
  norm_num
  ring

/-! ## Two prime modes -/

variable {N : ℕ} [NeZero N]

/-- The joint phase of two modes at the steps `a` and `b` of `N`: the product of the steps, out of `N`, of `2π`. -/
def steps (N : ℕ) (a b : ZMod N) : ℝ := 2 * Real.pi * (a.val * b.val) / N

/-- **THEOREM** (the exchange of two modes is a controlled phase). `Mutual` puts in one exchange between two prime modes `p` and `q`. It gives each
part of the state, where `p` is at the step `a` and `q` at `b`, the phase `steps N a b`. -/
theorem exchange_is_controlledPhase {p q : Nat.Primes} (h : p ≠ q) (a b : ZMod N) (ψ : WholeMaking.Amp) :
    (WholeMaking.mode N q).at_ b ((WholeMaking.mode N p).at_ a ((Mutual.both N h).make ψ)) =
      (controlledPhase (steps N)).beside (a, b) • (WholeMaking.mode N q).at_ b ((WholeMaking.mode N p).at_ a ψ) := by
  have k : (WholeMaking.mode N p).at_ a ((Mutual.both N h).make ψ) = Mutual.tilt (WholeMaking.mode N q) a ((WholeMaking.mode N p).at_ a ψ) :=
    (Mutual.both N h).what_make a ψ
  have e : Mutual.χ (a * b) = Complex.exp (steps N a b * Complex.I) := by
    have : a * b = ((a.val * b.val : ℕ) : ℤ) := by push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    rw [Mutual.χ, this, ZMod.stdAddChar_coe, steps]
    congr 1
    push_cast
    ring
  rw [k, controlledPhase_beside, ← e]
  exact Mutual.part_tilt _ a b _

/-- **THEOREM** (it entangles them). With two steps or more, modes that start in a product state, with a nonzero amplitude at every step, are left
entangled. -/
theorem exchange_entangles (hN : 1 < N) {f g : ZMod N → ℂ} (hf : ∀ a, f a ≠ 0) (hg : ∀ b, g b ≠ 0) :
    ¬ IsProduct ((controlledPhase (steps N)).change (both f g)) := by
  have : Fact (1 < N) := ⟨hN⟩
  have n : (1 : ℝ) < N := by exact_mod_cast hN
  have e : steps N 1 1 - steps N 1 0 - (steps N 0 1 - steps N 0 0) = 2 * Real.pi / N := by simp [steps, ZMod.val_one]
  have := Real.pi_pos
  refine entangled_of_angle _ (a := 1) (a' := 0) (b := 0) (b' := 1) ?_ ?_ hf hg
  · rw [e]; positivity
  · rw [e, abs_of_pos (by positivity)]
    exact div_lt_self (by positivity) n

end

end DimensionalUnification.SuperposedBodies

#print axioms DimensionalUnification.SuperposedBodies.Interaction.follows_wave
#print axioms DimensionalUnification.SuperposedBodies.Interaction.mean_field_is_blind
#print axioms DimensionalUnification.SuperposedBodies.Interaction.blind_of_meanField
#print axioms DimensionalUnification.SuperposedBodies.Interaction.entangled_iff
#print axioms DimensionalUnification.SuperposedBodies.mean_field_no_decoherence
#print axioms DimensionalUnification.SuperposedBodies.entangles_of_decoheres
#print axioms DimensionalUnification.SuperposedBodies.newton_entangles
#print axioms DimensionalUnification.SuperposedBodies.concurrence_eq
#print axioms DimensionalUnification.SuperposedBodies.exchange_is_controlledPhase
#print axioms DimensionalUnification.SuperposedBodies.exchange_entangles
